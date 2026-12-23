import Canon.Lemmas.DerivedGeometry.CanonicalModule.Functoriality
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DualisingForms
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology

/-!
# Top forms at a point of the dualising sheaf

At a point let the differentials of a ring `S` be the first homology `M₁` of a sheaf, let `κ`
identify the homology of the sheaf with that of an algebra `B`, semilinearly along `φ : S → H₀(B)`,
and let `A` map the homology `M_d` in degree `d` to a module `N` over an isomorphism of rings.
Then the top forms of the ring of `N` map to `N`: take the product in `B` of the classes of the
differentials and carry it back.  The map commutes with maps of these data.

## Main definitions and results

* `ProperPushforward.pointForms`: the map;
* `ProperPushforward.pointForms_natural`, `ProperPushforward.bijective_pointForms`.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k R R' : Type u} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']

/-- The map of differentials on exact differentials. -/
theorem differentialMap_D (f : R →ₐ[k] R') (r : R) :
    differentialMap f (KaehlerDifferential.D k R r) = KaehlerDifferential.D k R' (f r) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  exact KaehlerDifferential.map_D k k R R' r

/-- The map of differentials of the identity. -/
theorem differentialMap_id_apply (w : Ω[R⁄k]) : differentialMap (AlgHom.id k R) w = w := by
  have hw : w ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨r, rfl⟩ := h
    exact differentialMap_D _ r
  | zero => simp only [LinearMap.map_zero]
  | add v w _ _ hv hw => simp only [map_add, hv, hw]
  | smul r v _ hv =>
    rw [(differentialMap (AlgHom.id k R)).map_smulₛₗ, hv]
    rfl

end DerivedGeometry

namespace ProperPushforward

variable {k : Type u} [CommRing k] {B B' : CommDGAlgCat.{u} k} {S S' : CommAlgCat.{u} k}
  {M₁ Md : ModuleCat.{u} S} {M₁' Md' : ModuleCat.{u} S'} {N N' : RingModule k} {d : ℕ}
  {φ : S →+* B.homologyZero} {φ' : S' →+* B'.homologyZero}

/-- A semilinear map that respects exact differentials respects all. -/
theorem map_differentialMap (σ : S →ₐ[k] S') (ν : Ω[S⁄k] ≃ₗ[S] M₁) (ν' : Ω[S'⁄k] ≃ₗ[S'] M₁')
    (u₁ : M₁ →+ M₁') (hu₁ : ∀ (s : S) x, u₁ (s • x) = σ s • u₁ x)
    (hν : ∀ s, u₁ (ν (KaehlerDifferential.D k S s)) = ν' (KaehlerDifferential.D k S' (σ s)))
    (v : Ω[S⁄k]) : ν' (differentialMap σ v) = u₁ (ν v) := by
  have hv : v ∈ Submodule.span S (Set.range (KaehlerDifferential.D k S)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, rfl⟩ := h
    rw [hν, differentialMap_D]
  | zero => simp only [_root_.map_zero]
  | add v w _ _ hv hw => simp only [map_add, hv, hw]
  | smul s v _ hv =>
    rw [(differentialMap σ).map_smulₛₗ, ν'.map_smul, hv, ν.map_smul, hu₁]
    rfl

variable (A : (⟨S, Md⟩ : RingModule k) ⟶ N) [IsIso A.ring]

set_option synthInstance.maxHeartbeats 80000 in
/-- The classes in `B` of the differentials of the ring of the target. -/
def pointClasses (ν : Ω[S⁄k] ≃ₗ[S] M₁) (κ₁ : M₁ ≃+ B.homologyModule 1)
    (h₁ : ∀ (s : S) x, κ₁ (s • x) = φ s • κ₁ x) :
    Ω[N.ring⁄k] →ₛₗ[φ.comp (inv A.ring).hom.toRingHom] B.homologyModule 1 where
  toFun w := κ₁ (ν (differentialMap (inv A.ring).hom w))
  map_add' w w' := by simp only [map_add]
  map_smul' r w := by
    rw [(differentialMap (inv A.ring).hom).map_smulₛₗ, ν.map_smul, h₁]
    rfl

set_option synthInstance.maxHeartbeats 80000 in
/-- Carrying back from the algebra is semilinear. -/
theorem semilinear_back (κd : Md ≃+ B.homologyModule (d : ℤ))
    (hd : ∀ (s : S) x, κd (s • x) = φ s • κd x) (r : N.ring) (x : B.homologyModule (d : ℤ)) :
    A.map (κd.symm (φ.comp (inv A.ring).hom.toRingHom r • x)) = r • A.map (κd.symm x) := by
  obtain ⟨y, rfl⟩ := κd.surjective x
  rw [RingHom.comp_apply, ← hd, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  refine (A.map_smul _ _).trans (congrArg (· • A.map y) ?_)
  exact congrArg (fun f : N.ring ⟶ N.ring => f.hom r) (IsIso.inv_hom_id A.ring)

variable [Invertible (2 : k)]

set_option synthInstance.maxHeartbeats 80000 in
/-- **The top forms at a point.** -/
def pointForms (ν : Ω[S⁄k] ≃ₗ[S] M₁) (κ₁ : M₁ ≃+ B.homologyModule 1)
    (h₁ : ∀ (s : S) x, κ₁ (s • x) = φ s • κ₁ x) (κd : Md ≃+ B.homologyModule (d : ℤ))
    (hd : ∀ (s : S) x, κd (s • x) = φ s • κd x) :
    canonicalModule k N.ring d →ₗ[N.ring] N.module :=
  formsMap (pointClasses A ν κ₁ h₁) (A.map.comp κd.symm.toAddMonoidHom)
    fun r x => semilinear_back A κd hd r x

variable {A}

omit [Invertible (2 : k)] in
/-- The inverses of the maps of rings commute with a square of the data. -/
theorem inv_ring_comm {A' : (⟨S', Md'⟩ : RingModule k) ⟶ N'} [IsIso A'.ring] (g : N ⟶ N')
    (u : (⟨S, Md⟩ : RingModule k) ⟶ ⟨S', Md'⟩) (hA : A ≫ g = u ≫ A') (r : N.ring) :
    (inv A'.ring).hom (g.ring.hom r) = u.ring.hom ((inv A.ring).hom r) :=
  have hA₀ : A.ring ≫ g.ring = u.ring ≫ A'.ring := congrArg RingModule.Hom.ring hA
  congrArg (fun h : N.ring ⟶ S' => h.hom r)
    (show g.ring ≫ inv A'.ring = inv A.ring ≫ u.ring by
      rw [IsIso.comp_inv_eq, Category.assoc, ← hA₀, IsIso.inv_hom_id_assoc])

omit [Invertible (2 : k)] in
set_option synthInstance.maxHeartbeats 80000 in
/-- The classes of differentials commute with maps of the data. -/
theorem pointClasses_natural {ν : Ω[S⁄k] ≃ₗ[S] M₁} {κ₁ : M₁ ≃+ B.homologyModule 1}
    {h₁ : ∀ (s : S) x, κ₁ (s • x) = φ s • κ₁ x}
    {A' : (⟨S', Md'⟩ : RingModule k) ⟶ N'} [IsIso A'.ring] {ν' : Ω[S'⁄k] ≃ₗ[S'] M₁'}
    {κ₁' : M₁' ≃+ B'.homologyModule 1} {h₁' : ∀ (s : S') x, κ₁' (s • x) = φ' s • κ₁' x}
    (g : N ⟶ N') (u : (⟨S, Md⟩ : RingModule k) ⟶ ⟨S', Md'⟩) (hA : A ≫ g = u ≫ A')
    (u₁ : M₁ →+ M₁') (hu₁ : ∀ (s : S) x, u₁ (s • x) = u.ring.hom s • u₁ x)
    (hν : ∀ s, u₁ (ν (KaehlerDifferential.D k S s)) =
      ν' (KaehlerDifferential.D k S' (u.ring.hom s)))
    (f : B ⟶ B') (hκ₁ : ∀ x, κ₁' (u₁ x) = homologyModuleMap f 1 (κ₁ x)) (w : Ω[N.ring⁄k]) :
    pointClasses A' ν' κ₁' h₁' (differentialMap g.ring.hom w) =
      homologyModuleMap f 1 (pointClasses A ν κ₁ h₁ w) := by
  have e : (inv A'.ring).hom.comp g.ring.hom = u.ring.hom.comp (inv A.ring).hom :=
    AlgHom.ext (inv_ring_comm g u hA)
  refine Eq.trans ?_ (hκ₁ _)
  refine (congrArg (fun v => κ₁' (ν' v)) ((differentialMap_comp _ _ w).symm.trans
    ((congrArg (fun h => differentialMap h w) e).trans
      (differentialMap_comp _ _ w)))).trans ?_
  exact congrArg κ₁' (map_differentialMap u.ring.hom ν ν' u₁ hu₁ hν _)

omit [Invertible (2 : k)] [IsIso A.ring] in
set_option synthInstance.maxHeartbeats 80000 in
/-- Carrying back commutes with maps of the data. -/
theorem back_natural {κd : Md ≃+ B.homologyModule (d : ℤ)}
    {A' : (⟨S', Md'⟩ : RingModule k) ⟶ N'} {κd' : Md' ≃+ B'.homologyModule (d : ℤ)}
    (g : N ⟶ N') (u : (⟨S, Md⟩ : RingModule k) ⟶ ⟨S', Md'⟩) (hA : A ≫ g = u ≫ A') (f : B ⟶ B')
    (hκd : ∀ x, κd' (u.map x) = homologyModuleMap f (d : ℤ) (κd x))
    (x : B.homologyModule (d : ℤ)) :
    A'.map (κd'.symm (homologyModuleMap f (d : ℤ) x)) = g.map (A.map (κd.symm x)) := by
  obtain ⟨y, rfl⟩ := κd.surjective x
  rw [← hκd, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  exact (congrArg (fun h : (⟨S, Md⟩ : RingModule k) ⟶ N' => h.map y) hA).symm

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- **The map of top forms commutes with maps of the data**; for the first homology it is enough to
know this on exact differentials. -/
theorem pointForms_natural {ν : Ω[S⁄k] ≃ₗ[S] M₁} {κ₁ : M₁ ≃+ B.homologyModule 1}
    {h₁ : ∀ (s : S) x, κ₁ (s • x) = φ s • κ₁ x} {κd : Md ≃+ B.homologyModule (d : ℤ)}
    {hd : ∀ (s : S) x, κd (s • x) = φ s • κd x}
    {A' : (⟨S', Md'⟩ : RingModule k) ⟶ N'} [IsIso A'.ring] {ν' : Ω[S'⁄k] ≃ₗ[S'] M₁'}
    {κ₁' : M₁' ≃+ B'.homologyModule 1} {h₁' : ∀ (s : S') x, κ₁' (s • x) = φ' s • κ₁' x}
    {κd' : Md' ≃+ B'.homologyModule (d : ℤ)} {hd' : ∀ (s : S') x, κd' (s • x) = φ' s • κd' x}
    (g : N ⟶ N') (u : (⟨S, Md⟩ : RingModule k) ⟶ ⟨S', Md'⟩) (hA : A ≫ g = u ≫ A')
    (u₁ : M₁ →+ M₁') (hu₁ : ∀ (s : S) x, u₁ (s • x) = u.ring.hom s • u₁ x)
    (hν : ∀ s, u₁ (ν (KaehlerDifferential.D k S s)) =
      ν' (KaehlerDifferential.D k S' (u.ring.hom s)))
    (f : B ⟶ B') (hφ : ∀ s, φ' (u.ring.hom s) = homologyZeroMap f (φ s))
    (hκ₁ : ∀ x, κ₁' (u₁ x) = homologyModuleMap f 1 (κ₁ x))
    (hκd : ∀ x, κd' (u.map x) = homologyModuleMap f (d : ℤ) (κd x))
    (z : canonicalModule k N.ring d) :
    g.map (pointForms A ν κ₁ h₁ κd hd z) =
      pointForms A' ν' κ₁' h₁' κd' hd' (canonicalModuleMap g.ring.hom d z) :=
  by
  have e₁ : ∀ r : N.ring, (φ'.comp (inv A'.ring).hom.toRingHom) (g.ring.hom r) =
      homologyZeroMap f ((φ.comp (inv A.ring).hom.toRingHom) r) := fun r =>
    (congrArg φ' (inv_ring_comm g u hA r)).trans (hφ _)
  have e₂ := pointClasses_natural (h₁ := h₁) (h₁' := h₁') g u hA u₁ hu₁ hν f hκ₁
  have e₃ : ∀ x, (A'.map.comp κd'.symm.toAddMonoidHom) (homologyModuleMap f (d : ℤ) x) =
      g.map ((A.map.comp κd.symm.toAddMonoidHom) x) := back_natural g u hA f hκd
  unfold pointForms
  refine (formsMap_natural (pointClasses A ν κ₁ h₁) (pointClasses A' ν' κ₁' h₁')
    (A.map.comp κd.symm.toAddMonoidHom) (A'.map.comp κd'.symm.toAddMonoidHom) _ _ g.ring.hom f e₁ e₂ g.map e₃ z).symm

set_option synthInstance.maxHeartbeats 80000 in
/-- **When the map of top forms is bijective.** -/
theorem bijective_pointForms {ν : Ω[S⁄k] ≃ₗ[S] M₁} {κ₁ : M₁ ≃+ B.homologyModule 1}
    {h₁ : ∀ (s : S) x, κ₁ (s • x) = φ s • κ₁ x} {κd : Md ≃+ B.homologyModule (d : ℤ)}
    {hd : ∀ (s : S) x, κd (s • x) = φ s • κd x}
    (hφ : Function.Bijective φ) (hA : Function.Bijective A.map)
    (e : Module.Basis (Fin d) B.homologyZero (B.homologyModule 1))
    (t : Module.Basis Unit B.homologyZero (B.homologyModule (d : ℤ))) (ht : t () = classProduct e) :
    Function.Bijective (pointForms A ν κ₁ h₁ κd hd) := by
  have hinv : Function.Bijective (inv A.ring).hom :=
    Function.bijective_iff_has_inverse.2 ⟨A.ring.hom,
      fun r => congrArg (fun f : N.ring ⟶ N.ring => f.hom r) (IsIso.inv_hom_id A.ring),
      fun s => congrArg (fun f : S ⟶ S => f.hom s) (IsIso.hom_inv_id A.ring)⟩
  refine bijective_formsMap _ _ _ (hφ.comp hinv) ?_ (hA.comp κd.symm.bijective) e t ht
  have hd₀ : Function.Bijective (differentialMap (inv A.ring).hom) :=
    Function.bijective_iff_has_inverse.2 ⟨differentialMap A.ring.hom,
      fun w => (differentialMap_comp _ _ w).symm.trans
        ((congrArg (fun h => differentialMap h w) (show A.ring.hom.comp (inv A.ring).hom =
          AlgHom.id k N.ring from congrArg CommAlgCat.Hom.hom (IsIso.inv_hom_id A.ring))).trans
            (differentialMap_id_apply w)),
      fun w => (differentialMap_comp _ _ w).symm.trans
        ((congrArg (fun h => differentialMap h w) (show (inv A.ring).hom.comp A.ring.hom =
          AlgHom.id k S from congrArg CommAlgCat.Hom.hom (IsIso.hom_inv_id A.ring))).trans
            (differentialMap_id_apply w))⟩
  exact κ₁.bijective.comp (ν.bijective.comp hd₀)

end ProperPushforward

end

import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomotopyTest
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Connectivity
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCells

/-!
# Derivation tests along quasi-isomorphisms

Let `f : M ⟶ B` be a quasi-isomorphism under `R`, where maps out of `B` under `R` lift against
surjections with acyclic kernel.  A section of the mapping path algebra is a homotopy inverse of
`f`, so a test on `B` is null as soon as its restriction to `M` is.

## Main definitions

* `CommDGAlgCat.HasSectionLifts φ`: maps out of the target lift against acyclic surjections.

## Main results

* `DerivedGeometry.CellExtension.hasSectionLifts`, `DerivedGeometry.SquareExtension.hasSectionLifts`:
  cell and square extensions have the lifting property.
* `CommDGAlgCat.exists_primitive_of_quasiIso`: the transfer.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {R B M : CommDGAlgCat.{u} k}

/-- Maps out of `B` extending a given one on `R` lift against surjections with acyclic kernel. -/
def HasSectionLifts (φ : R ⟶ B) : Prop :=
  ∀ {S T : CommDGAlgCat.{u} k} (p : S ⟶ T),
    (∀ m, ∀ b ∈ T.obj.deg m, ∃ a ∈ S.obj.deg m, p.hom.toAlgHom a = b) →
    (∀ m : ℤ, ∀ a ∈ S.obj.deg m, p.hom.toAlgHom a = 0 → S.obj.d a = 0 →
      ∃ c ∈ S.obj.deg (m + 1), p.hom.toAlgHom c = 0 ∧ S.obj.d c = a) →
    ∀ (g : R ⟶ S) (F : B ⟶ T), g ≫ p = φ ≫ F → ∃ L : B ⟶ S, φ ≫ L = g ∧ L ≫ p = F

/-- A composite of maps with the lifting property has it. -/
theorem HasSectionLifts.comp {φ : R ⟶ B} (hφ : HasSectionLifts φ) {C : CommDGAlgCat.{u} k}
    {ψ : B ⟶ C} (hψ : HasSectionLifts ψ) : HasSectionLifts (φ ≫ ψ) := by
  intro S T p hs hk g F hgF
  obtain ⟨L, hL, hLp⟩ := hφ p hs hk g (ψ ≫ F) (hgF.trans (Category.assoc _ _ _))
  obtain ⟨L', hL', hLp'⟩ := hψ p hs hk L F hLp
  exact ⟨L', by rw [Category.assoc, hL', hL], hLp'⟩

variable [Algebra ℚ k]

/-- A map is the start of the paths of a quasi-isomorphism, and the end point is surjective with
acyclic kernel. -/
theorem exists_primitive_mappingPath (f : M ⟶ B)
    (hinj : ∀ m : ℤ, ∀ b ∈ M.obj.deg m, M.obj.d b = 0 → ∀ a ∈ B.obj.deg (m + 1),
      f.hom.toAlgHom b = B.obj.d a → ∃ b' ∈ M.obj.deg (m + 1), M.obj.d b' = b)
    (hsurj : ∀ m : ℤ, ∀ a ∈ B.obj.deg m, B.obj.d a = 0 → ∃ b ∈ M.obj.deg m, M.obj.d b = 0 ∧
      ∃ c ∈ B.obj.deg (m + 1), f.hom.toAlgHom b + B.obj.d c = a)
    (m : ℤ) {z : (Connectivity.mappingPath f).obj.carrier}
    (hz : z ∈ (Connectivity.mappingPath f).obj.deg m)
    (hπz : (Connectivity.endpoint f).hom.toAlgHom z = 0)
    (hdz : (Connectivity.mappingPath f).obj.d z = 0) :
    ∃ w ∈ (Connectivity.mappingPath f).obj.deg (m + 1),
      (Connectivity.endpoint f).hom.toAlgHom w = 0 ∧
        (Connectivity.mappingPath f).obj.d w = z := by
  obtain ⟨b, hb, hdb, a, ha, hba, w, hw, hπw, rfl⟩ :=
    Connectivity.exists_pair_add_boundary f hz hπz hdz
  obtain ⟨b₁, hb₁, rfl⟩ := hinj m b hb hdb a ha hba
  obtain ⟨b', hb', hdb', c, hc, hac⟩ := hsurj (m + 1) (a - f.hom.toAlgHom b₁)
    (sub_mem ha (f.hom.map_mem hb₁))
    (by rw [map_sub, ← f.hom.map_d, hba, sub_self])
  obtain ⟨w', hw', hπw', hdw'⟩ :=
    Connectivity.exists_primitive_pair_boundary f (add_mem hb₁ hb') hc
  refine ⟨w' + w, add_mem hw' hw, by rw [map_add, hπw', hπw, add_zero], ?_⟩
  rw [map_add, hdw', map_add, hdb', add_zero, map_add, add_assoc, hac, add_sub_cancel]

omit [Algebra ℚ k] in
/-- The end point is surjective in each degree. -/
theorem exists_preimage_endpoint (f : M ⟶ B) (m : ℤ) {a : B.obj.carrier}
    (ha : a ∈ B.obj.deg m) :
    ∃ z ∈ (Connectivity.mappingPath f).obj.deg m,
      (Connectivity.endpoint f).hom.toAlgHom z = a :=
  ⟨Connectivity.ofPath f _ (Connectivity.eval_mul_coord a),
    Connectivity.ofPath_mem f _ (Connectivity.mul_coord_mem ha), by
      rw [Connectivity.endpoint_apply, Connectivity.ofPath, fibreSnd_mk, map_mul,
        PathForms.eval_const, PathForms.eval_coord, if_pos rfl, mul_one]⟩

variable {φ : R ⟶ B} {ψ : R ⟶ M} {T : Type u} [CommRing T] [Algebra k T]
  {ε : B.obj.carrier →ₐ[k] T} {N : Type u} [AddCommGroup N] [Module k N] [Module T N]
  [IsScalarTower k T N] {j : ℤ}

/-- **Transfer of tests along a quasi-isomorphism.** -/
theorem exists_primitive_of_quasiIso (f : M ⟶ B) (hf : ψ ≫ f = φ) (hlift : HasSectionLifts φ)
    (hB : ∀ n : ℤ, n < 0 → ∀ x ∈ B.obj.deg n, x = 0)
    (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0) (hεd : ∀ x, ε (B.obj.d x) = 0)
    (hinj : ∀ m : ℤ, ∀ b ∈ M.obj.deg m, M.obj.d b = 0 → ∀ a ∈ B.obj.deg (m + 1),
      f.hom.toAlgHom b = B.obj.d a → ∃ b' ∈ M.obj.deg (m + 1), M.obj.d b' = b)
    (hsurj : ∀ m : ℤ, ∀ a ∈ B.obj.deg m, B.obj.d a = 0 → ∃ b ∈ M.obj.deg m, M.obj.d b = 0 ∧
      ∃ c ∈ B.obj.deg (m + 1), f.hom.toAlgHom b + B.obj.d c = a)
    {D : B.obj.carrier →ₗ[k] N} (hD : IsDerivationInto φ ε D j) (hDd : ∀ x, D (B.obj.d x) = 0)
    {h : M.obj.carrier →ₗ[k] N} (hh : IsDerivationInto ψ (ε.comp f.hom.toAlgHom) h (j - 1))
    (hDh : ∀ x, D (f.hom.toAlgHom x) = h (M.obj.d x)) :
    ∃ h' : B.obj.carrier →ₗ[k] N, IsDerivationInto φ ε h' (j - 1) ∧
      ∀ x, D x = h' (B.obj.d x) := by
  let : Module Tᵐᵒᵖ N :=
    Module.compHom N ((RingEquiv.toOpposite T).symm : Tᵐᵒᵖ ≃+* T).toRingHom
  have : IsCentralScalar T N := ⟨fun _ _ => rfl⟩
  obtain ⟨σ, hσ, hσp⟩ := hlift (Connectivity.endpoint f)
    (fun m b hb => exists_preimage_endpoint f m hb)
    (fun m a ha h₁ h₂ => exists_primitive_mappingPath f hinj hsurj m ha h₁ h₂)
    (ψ ≫ Connectivity.inclusion f) (𝟙 B) (by
      rw [Category.comp_id, ← hf, Category.assoc]
      refine congrArg (ψ ≫ ·) (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b => ?_)))
      exact Connectivity.endpoint_inclusion f b)
  let g : B ⟶ M := σ ≫ fibreFst f (PathForms.eval B 0)
  let H : B ⟶ PathForms.obj B := σ ≫ fibreSnd f (PathForms.eval B 0)
  have hg : ∀ r, g.hom.toAlgHom (φ.hom.toAlgHom r) = ψ.hom.toAlgHom r := fun r => by
    show (fibreFst f (PathForms.eval B 0)).hom.toAlgHom (σ.hom.toAlgHom (φ.hom.toAlgHom r)) = _
    rw [show σ.hom.toAlgHom (φ.hom.toAlgHom r) = _ from
      congrArg (fun F : R ⟶ Connectivity.mappingPath f => F.hom.toAlgHom r) hσ]
    show (fibreFst f (PathForms.eval B 0)).hom.toAlgHom
      ((Connectivity.inclusion f).hom.toAlgHom (ψ.hom.toAlgHom r)) = _
    rw [Connectivity.inclusion, fibreFst_lift]
    rfl
  have hHR : ∀ r, H.hom.toAlgHom (φ.hom.toAlgHom r) =
      (PathForms.const B).hom.toAlgHom (φ.hom.toAlgHom r) := fun r => by
    show (fibreSnd f (PathForms.eval B 0)).hom.toAlgHom (σ.hom.toAlgHom (φ.hom.toAlgHom r)) = _
    rw [show σ.hom.toAlgHom (φ.hom.toAlgHom r) = _ from
      congrArg (fun F : R ⟶ Connectivity.mappingPath f => F.hom.toAlgHom r) hσ]
    show (fibreSnd f (PathForms.eval B 0)).hom.toAlgHom
      ((Connectivity.inclusion f).hom.toAlgHom (ψ.hom.toAlgHom r)) = _
    rw [Connectivity.inclusion, fibreSnd_lift, ← hf]
    rfl
  have hH₀ : ∀ x, (PathForms.eval B 0).hom.toAlgHom (H.hom.toAlgHom x) =
      f.hom.toAlgHom (g.hom.toAlgHom x) := fun x => (σ.hom.toAlgHom x).2.symm
  have hH₁ : ∀ x, (PathForms.eval B 1).hom.toAlgHom (H.hom.toAlgHom x) = x := fun x =>
    congrArg (fun F : B ⟶ B => F.hom.toAlgHom x) hσp
  have hεg : ∀ x, ε (f.hom.toAlgHom (g.hom.toAlgHom x)) = ε x := fun x => by
    induction x using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | @homogeneous m a =>
      rcases eq_or_ne m 0 with rfl | hm
      · have h' := PathForms.integral_d (H.hom.toAlgHom a.1)
        rw [← H.hom.map_d, hB _ (by omega) _ (B.obj.d_mem a.2), map_zero, map_zero, hH₁, hH₀] at h'
        have h'' := congrArg ε h'.symm
        rwa [map_sub, map_sub, hεd, sub_zero, map_zero, sub_eq_zero, eq_comm] at h''
      · rw [hε₀ m hm _ a.2, hε₀ m hm _ (f.hom.map_mem (g.hom.map_mem a.2))]
  obtain ⟨k', hk', hDk⟩ := exists_of_homotopy_between hB hε₀ hεd hD hDd
    (H ≫ PathForms.map (testHom hε₀ hεd hD hDd))
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => by
      show (PathForms.map (testHom hε₀ hεd hD hDd)).hom.toAlgHom
          (H.hom.toAlgHom (φ.hom.toAlgHom r)) =
        (PathForms.const _).hom.toAlgHom
          ((testHom hε₀ hεd hD hDd).hom.toAlgHom (φ.hom.toAlgHom r))
      rw [hHR]
      exact PathForms.map_const _ _)))
    (D ∘ₗ f.hom.toAlgHom.toLinearMap ∘ₗ g.hom.toAlgHom.toLinearMap)
    (fun x => by
      refine (PathForms.eval_map _ _ _).trans ?_
      refine (congrArg _ (hH₀ x)).trans ?_
      rw [testHom_apply, hεg]
      rfl)
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
      (PathForms.eval_map _ _ _).trans (congrArg _ (hH₁ x)))))
  refine ⟨k' + h ∘ₗ g.hom.toAlgHom.toLinearMap, ⟨fun m hm x hx => ?_, fun r => ?_, fun a b => ?_⟩,
    fun x => ?_⟩
  · simp [hk'.eq_zero_of_ne m hm x hx, hh.eq_zero_of_ne m hm _ (g.hom.map_mem hx)]
  · simp [hk'.map_image, hg, hh.map_image]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hk'.leibniz,
      map_mul, hh.leibniz, AlgHom.comp_apply, hεg, smul_add]
    abel
  · have h₁ : D x - D (f.hom.toAlgHom (g.hom.toAlgHom x)) = k' (B.obj.d x) := hDk x
    rw [LinearMap.add_apply, ← h₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply, g.hom.map_d,
      ← hDh, sub_add_cancel]

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- Cell extensions of connective algebras have the lifting property. -/
theorem CellExtension.hasSectionLifts [Algebra ℚ k] {R : CommDGAlgCat.{u} k}
    (E : CellExtension R) (hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0) :
    HasSectionLifts E.incl := by
  intro S T p hs hk g F hgF
  obtain ⟨L, hL, hLp⟩ := E.exists_lift g hR (J := PUnit.{1}) (fun _ => p) (fun _ => F)
    (fun _ => hgF.symm)
    (fun i => by
      obtain ⟨a, ha, he⟩ := hs _ _ (F.hom.map_mem (E.gen_mem i))
      exact ⟨a, ha, fun _ => he⟩)
    fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hc₀, hcd⟩ := hk _ b hb (hb₀ ⟨⟩) hdb
      exact ⟨c, by simpa using hc, fun _ => hc₀, hcd⟩
  exact ⟨L, hL, hLp ⟨⟩⟩

/-- Extensions by square cells have the lifting property. -/
theorem SquareExtension.hasSectionLifts {R E : CommDGAlgCat.{u} k} {ι : R ⟶ E} {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) (zeroCycles R)} (P : SquareExtension ι f) :
    HasSectionLifts ι := by
  intro S T p hs hk g F hgF
  have hx : ∀ i, ∃ a : zeroCycles S, zeroCyclesMap p a = zeroCyclesMap F (P.x i) := fun i => by
    obtain ⟨a, ha, he⟩ := hs 0 _ (zeroCyclesMap F (P.x i)).2.1
    have h₀ : p.hom.toAlgHom (S.obj.d a) = 0 := by
      rw [p.hom.map_d, he]
      exact (zeroCyclesMap F (P.x i)).2.2
    obtain ⟨c, hc, hc₀, hcd⟩ := hk _ _ (S.obj.d_mem ha) h₀ (S.obj.d_d a)
    refine ⟨⟨a - c, sub_mem ha (by simpa using hc), show S.obj.d (a - c) = 0 by
      rw [map_sub, hcd, sub_self]⟩, Subtype.ext ?_⟩
    show p.hom.toAlgHom (a - c) = _
    rw [map_sub, he, hc₀, sub_zero]
  choose a ha using hx
  have hy : ∀ l, ∃ b ∈ S.obj.deg 1, p.hom.toAlgHom b = F.hom.toAlgHom (P.y l).1 ∧
      S.obj.d b = (MvPolynomial.eval₂ (zeroCyclesMap g).toRingHom a (f l)).1 := fun l => by
    set v := MvPolynomial.eval₂ (zeroCyclesMap g).toRingHom a (f l) with hv
    have hpv : p.hom.toAlgHom v.1 = F.hom.toAlgHom (E.obj.d (P.y l).1) := by
      refine (congrArg Subtype.val (?_ : zeroCyclesMap p v = zeroCyclesMap F
        (MvPolynomial.eval₂ (zeroCyclesMap ι).toRingHom P.x (f l)))).trans
          (congrArg F.hom.toAlgHom (P.d_y l).symm)
      refine (MvPolynomial.eval₂_comp_left (zeroCyclesMap p).toRingHom _ a (f l)).trans
        (Eq.trans ?_ (MvPolynomial.eval₂_comp_left (zeroCyclesMap F).toRingHom _ P.x (f l)).symm)
      rw [show (⇑(zeroCyclesMap p).toRingHom ∘ a) = ⇑(zeroCyclesMap F).toRingHom ∘ P.x from
        funext ha]
      congr 1
      refine RingHom.ext fun c => Subtype.ext ?_
      exact congrArg (fun G : R ⟶ T => G.hom.toAlgHom c.1) hgF
    obtain ⟨b, hb, hpb⟩ := hs 1 _ (F.hom.map_mem (P.y l).2)
    obtain ⟨c, hc, hc₀, hcd⟩ := hk 0 (v.1 - S.obj.d b)
      (sub_mem v.2.1 (by simpa using S.obj.d_mem hb))
      (by rw [map_sub, hpv, p.hom.map_d, hpb, F.hom.map_d, sub_self])
      (by rw [map_sub, v.2.2, S.obj.d_d, sub_zero])
    exact ⟨b + c, add_mem hb (by simpa using hc), by rw [map_add, hpb, hc₀, add_zero],
      by rw [map_add, hcd, add_sub_cancel]⟩
  choose b hb hpb hdb using hy
  obtain ⟨L, hL, hLx, hLy⟩ := P.exists_desc g a (fun l => ⟨b l, hb l⟩) hdb
  refine ⟨L, hL, P.hom_ext ?_ (fun i => ?_) fun l => ?_⟩
  · rw [← Category.assoc, hL, hgF]
  · exact (congrArg (zeroCyclesMap p) (hLx i)).trans (ha i)
  · exact (congrArg p.hom.toAlgHom (hLy l)).trans (hpb l)

end DerivedGeometry

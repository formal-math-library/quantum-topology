import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# Morphisms of the operator category given position by position

A morphism of tuples of dg modules with one position over each position of the target is a
family of semilinear maps, and composition with it has no sign.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.unaryHom`: the morphism of a family.
* `DerivedGeometry.ModuleTuple.comp_unaryHom_maps`: composition.
* `DerivedGeometry.ModuleTuple.exists_unaryHom_of_isQuasiIso`: quasi-isomorphisms of tuples over
  one algebra are such morphisms, given by quasi-isomorphisms.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace ModuleTuple

variable {W X Y : ModuleTuple.{u} k}

/-- The morphism given by semilinear maps from one position over each position of the target. -/
noncomputable def unaryHom (φ : X.alg ⟶ Y.alg) (α : X.index ⟶ Y.index)
    (src : Fin Y.index.card → Fin X.index.card) (hsrc : ∀ j, fibre α j = {src j})
    (Φ : ∀ j, X.obj (src j) ⟶ DGModule.restrictScalars φ.hom (Y.obj j)) : X ⟶ Y where
  algHom := φ
  indexHom := α
  maps j := MultilinearMap.ofSemilinear φ.hom X.obj (src j) (hsrc j) (Y.obj j)
    (Φ j).toLinearMap.toAddMonoidHom (fun h => (Φ j).map_mem h)
    (fun r u => (Φ j).toLinearMap.map_smul r u) (fun u => (Φ j).map_d u)

variable (φ : X.alg ⟶ Y.alg) (α : X.index ⟶ Y.index)
  (src : Fin Y.index.card → Fin X.index.card) (hsrc : ∀ j, fibre α j = {src j})
  (Φ : ∀ j, X.obj (src j) ⟶ DGModule.restrictScalars φ.hom (Y.obj j))

/-- The values of such a morphism. -/
theorem unaryHom_maps (j : Fin Y.index.card) (x : ∀ a, (X.obj a).Homog) :
    ((unaryHom φ α src hsrc Φ).maps j).toFun x = (Φ j).toLinearMap (x (src j)).val :=
  rfl

/-- A morphism followed by one given position by position: there is no sign. -/
theorem comp_unaryHom_maps (g : W ⟶ X) (j : Fin Y.index.card) (x : ∀ a, (W.obj a).Homog) :
    ((g ≫ unaryHom φ α src hsrc Φ).maps j).toFun x =
      (Φ j).toLinearMap ((g.maps (src j)).toFun x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (Φ j).toLinearMap ((g.maps (src j)).toFun x) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ c, c ∈ fibre (g.indexHom ≫ α : W.index ⟶ Y.index) j →
      g.indexHom c = some (src j) := fun c hc => by
    have hc' : (g.indexHom c).bind α = some j := mem_fibre.1 hc
    obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1 hc'
    have hmem : l ∈ fibre α j := mem_fibre.2 hl'
    rw [hsrc, Finset.mem_singleton] at hmem
    rw [hl, hmem]
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

end ModuleTuple

namespace MultilinearMap

variable {A : DGAlgCat.{u} k} {p : ℕ} {M : Fin p → DGModule A} {N : DGModule A}
  {S : Finset (Fin p)}

/-- A map with one input over one algebra is a map of modules. -/
theorem exists_hom_eq (f : MultilinearMap (𝟙 A) M S N) {a : Fin p} (hS : S = {a}) :
    ∃ g : M a ⟶ N, ∀ x, f.toFun x = g.toLinearMap (x a).val := by
  classical
  subst hS
  have ha : a ∈ ({a} : Finset (Fin p)) := Finset.mem_singleton_self a
  let z : ∀ b, (M b).Homog := fun b => (M b).zeroHomog
  let _ := (M a).isInternal.chooseDecomposition
  let g₀ : (M a).carrier →+ N.carrier :=
    (DirectSum.toAddMonoid fun n => f.inSlot ha z n).comp (decomposeAddEquiv (M a).deg).toAddMonoidHom
  have hslot : ∀ (x : ∀ b, (M b).Homog) (w : (M a).Homog),
      f.toFun (DGModule.slot x a w) = f.toFun (DGModule.slot z a w) := fun x w =>
    f.congr' fun b hb => by
      rw [Finset.mem_singleton.1 hb]
      simp
  have hg₀ : ∀ (n : ℤ) (u : (M a).carrier) (hu : u ∈ (M a).deg n),
      g₀ u = f.toFun (DGModule.slot z a ⟨n, u, hu⟩) := fun n u hu => by
    show DirectSum.toAddMonoid (fun n => f.inSlot ha z n) (decompose (M a).deg u) = _
    rw [decompose_of_mem _ hu, DirectSum.toAddMonoid_of]
    rfl
  have hbefore : ∀ d : Fin p → ℤ, before {a} a d = 0 := fun d =>
    Finset.sum_eq_zero fun b hb => if_neg (by simp [Finset.mem_singleton.1 hb])
  have hmem : ∀ {n : ℤ} {u : (M a).carrier}, u ∈ (M a).deg n → g₀ u ∈ N.deg n := by
    intro n u hu
    have hs : ∑ b ∈ ({a} : Finset (Fin p)), (DGModule.slot z a ⟨n, u, hu⟩ b).degree = n := by
      rw [Finset.sum_singleton]
      simp
    have h := f.mem' (DGModule.slot z a ⟨n, u, hu⟩)
    rw [hs] at h
    rw [hg₀ n u hu]
    exact h
  have hsmul : ∀ (r : A.carrier) (u : (M a).carrier), g₀ (r • u) = r • g₀ u := by
    intro r u
    induction r using DirectSum.Decomposition.inductionOn A.deg with
    | zero => rw [zero_smul, map_zero, zero_smul]
    | add r s hr hs => rw [add_smul, map_add, hr, hs, add_smul]
    | @homogeneous e r =>
      induction u using DGModule.induction_on with
      | h₀ => rw [smul_zero, map_zero, smul_zero]
      | hadd u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
      | hmem n u hu =>
        rw [hg₀ n u hu, hg₀ (e + n) _ ((M a).smul_mem r.2 hu)]
        have h := f.map_smul' ha (DGModule.slot z a ⟨n, u, hu⟩) r.1 r.2
        rw [hbefore, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at h
        refine Eq.trans ?_ (h.trans rfl)
        refine Eq.trans ?_ (hslot _ _).symm
        refine congrArg f.toFun (congrArg (DGModule.slot z a) ?_)
        simp [DGModule.Homog.ext_iff]
  have hd : ∀ u, g₀ ((M a).d u) = N.d (g₀ u) := by
    intro u
    induction u using DGModule.induction_on with
    | h₀ => rw [map_zero, map_zero, map_zero]
    | hadd u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | hmem n u hu =>
      rw [hg₀ n u hu, hg₀ (n - 1) _ ((M a).d_mem hu), f.d_apply', Finset.sum_singleton, hbefore,
        Int.negOnePow_zero, Units.val_one, one_smul, hslot]
      refine (hslot _ _).symm.trans (congrArg f.toFun (congrArg _ ?_))
      simp [DGModule.Homog.ext_iff]
  refine ⟨{ toLinearMap := { toFun := g₀, map_add' := map_add g₀, map_smul' := hsmul }
            map_mem := hmem
            map_d := hd }, fun x => ?_⟩
  refine Eq.trans ?_ (hg₀ _ _ (x a).mem).symm
  exact f.congr' fun b hb => by
    rw [Finset.mem_singleton.1 hb]
    simp

end MultilinearMap

namespace ModuleTuple

variable {R : CommDGAlgCat.{u} k} {m n : FinPtd.{u}}

/-- A map of modules over one algebra, as a map into the restriction along the identity. -/
def toRestrictId {M N : DGModule R.obj} (g : M ⟶ N) :
    M ⟶ DGModule.restrictScalars (𝟙 R : R ⟶ R).hom N where
  toLinearMap :=
    { toFun := g.toLinearMap
      map_add' := g.toLinearMap.map_add
      map_smul' := g.toLinearMap.map_smul }
  map_mem h := g.map_mem h
  map_d x := g.map_d x

/-- A bijection of positions has one position over each. -/
theorem exists_fibre_eq_singleton {m n : FinPtd.{u}} (α : m ⟶ n) [IsIso α] (j : Fin n.card) :
    ∃ a, fibre α j = {a} := by
  have h₁ : (inv α j).bind α = some j := congrFun (IsIso.inv_hom_id α) j
  obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 h₁
  refine ⟨a, Finset.ext fun b => ?_⟩
  rw [mem_fibre, Finset.mem_singleton]
  refine ⟨fun hb => ?_, fun hb => hb ▸ ha'⟩
  have h₂ : (α b).bind (inv α) = some b := congrFun (IsIso.hom_inv_id α) b
  rw [hb, Option.bind_some, ha] at h₂
  exact (Option.some_injective _ h₂).symm

variable {M : Fin m.card → DGModule R.obj} {N : Fin n.card → DGModule R.obj}

/-- A quasi-isomorphism of tuples over one algebra is given by quasi-isomorphisms position by
position along a bijection. -/
theorem exists_unaryHom_of_isQuasiIso
    (f : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩) (hA : f.algHom = 𝟙 R)
    (hf : IsQuasiIso f) :
    ∃ (src : Fin n.card → Fin m.card) (hsrc : ∀ j, fibre f.indexHom j = {src j})
      (g : ∀ j, M (src j) ⟶ N j), (∀ j, DGModule.quasiIsomorphisms R.obj (g j)) ∧
        f = unaryHom (X := ⟨R, m, M⟩) (Y := ⟨R, n, N⟩) (𝟙 R) f.indexHom src hsrc
          (fun j => toRestrictId (g j)) := by
  obtain ⟨φ, α, maps⟩ := f
  change φ = 𝟙 R at hA
  subst hA
  obtain ⟨hiso, hq⟩ := hf
  have hiso : IsIso α := hiso
  choose src hsrc using fun j : Fin n.card => exists_fibre_eq_singleton α j
  have hex : ∀ j : Fin n.card, ∃ g : M (src j) ⟶ N j,
      ∀ x, (maps j).toFun x = g.toLinearMap (x (src j)).val := fun j =>
    MultilinearMap.exists_hom_eq (A := R.obj) (maps j) (hsrc j)
  choose g hg using hex
  refine ⟨src, hsrc, g, fun j l => ?_, ModuleTuple.Hom.ext rfl rfl fun j x => hg j x⟩
  have ha : α (src j) = some j := mem_fibre.1 (hsrc j ▸ Finset.mem_singleton_self _)
  have hsingle : ∀ (x : (M (src j)).carrier) (hx : x ∈ (M (src j)).deg l),
      (maps j).single (src j) l x hx = (g j).toLinearMap x := fun x hx => by
    refine (hg j _).trans ?_
    simp
  obtain ⟨hs, hi⟩ := hq (src j) j ha l
  refine ⟨fun y hy => ?_, fun x hx hb => hi x hx ((hsingle x hx.1).symm ▸ hb)⟩
  obtain ⟨x, hx, hxy⟩ := hs y hy
  exact ⟨x, hx, hsingle x hx.1 ▸ hxy⟩

end ModuleTuple

end DerivedGeometry

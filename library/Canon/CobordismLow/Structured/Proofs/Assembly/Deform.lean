import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.CobordismLow.Structured.Proofs.Assembly.ExtSing
import Canon.CobordismLow.Structured.Proofs.Assembly.Over
import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOverLocal
import Canon.CobordismLow.Structured.Proofs.Frames.Restrict
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.Exhaustion
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# An equivariant deformation over a part of the base

Let the part of a principal bundle over a subset `V` of the base deform equivariantly, staying
over `V`, into the part over a subset `A ⊆ V`, keeping the part over `A` there.  The deformation
descends to the base, so the simplices of `A` model those of `V`; it moves classes of points and
vectors, so the bordisms with classes over `A` model those with classes over `V`.

## Main definitions

* `CobordismLow.overSet π hπ S`: the points over a subset of the base, as an invariant subspace.

## Main results

* `CobordismLow.isWeakEquivalence_extSub_of_deformation`: the simplices of the base.
* `CobordismLow.isWeakEquivalence_valueSub_of_deformation`: the bordisms with fields of classes.
* `CobordismLow.isLocal_overMap_of_deformation`: locality of the comparison passes from `A` to `V`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord Topology
open scoped unitInterval

noncomputable section

namespace CobordismLow

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {π : C(P, X)}

/-- The points over a subset of the base, as an invariant subspace. -/
def overSet (π : C(P, X)) (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)
    (S : Set X) : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P where
  carrier := π ⁻¹' S
  smul_mem' g p hp := by
    rw [mem_preimage, hπ g p]
    exact hp

variable {A V : Set X} {L : I × {p : P // π p ∈ V} → P}

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] in
/-- An equivariant deformation of the part over `V` descends to `V`. -/
theorem exists_base_deformation (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    (hLc : Continuous L)
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : P) (hp : π p ∈ V)
      (hgp : π (g • p) ∈ V), L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩))
    (hV : ∀ q, π (L q) ∈ V) :
    ∃ H : C(I × V, V), ∀ q : I × {p : P // π p ∈ V}, (H (q.1, ⟨π q.2, q.2.2⟩)).1 = π (L q) := by
  let r : {p : P // π p ∈ V} → V := fun p => ⟨π p, p.2⟩
  have hr : IsOpenQuotientMap r := by
    refine ⟨fun x => ?_, (π.continuous.comp continuous_subtype_val).subtype_mk _,
      fun U hU => ?_⟩
    obtain ⟨p, hp⟩ := h.surjective x.1
    exact ⟨⟨p, hp.symm ▸ x.2⟩, Subtype.ext hp⟩
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
    have hr : r '' (Subtype.val ⁻¹' O) = Subtype.val ⁻¹' (π '' O) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, hp, rfl⟩
      · rintro ⟨p, hp, hpx⟩
        exact ⟨⟨p, show π p ∈ V from hpx.symm ▸ x.2⟩, hp, Subtype.ext hpx⟩
    rw [hr]
    exact (h.isOpenMap O hO).preimage continuous_subtype_val
  have hq : IsOpenQuotientMap (Prod.map id r : I × {p : P // π p ∈ V} → I × V) :=
    IsOpenQuotientMap.id.prodMap hr
  let f : C(I × {p : P // π p ∈ V}, V) :=
    ⟨fun q => ⟨π (L q), hV q⟩, (π.continuous.comp hLc).subtype_mk _⟩
  have hf : Function.FactorsThrough f
      (⟨Prod.map id r, hq.continuous⟩ : C(I × {p : P // π p ∈ V}, I × V)) := by
    intro q q' e
    obtain ⟨ht, hx⟩ := Prod.ext_iff.1 e
    obtain ⟨t, p, hp⟩ := q
    obtain ⟨t', p', hp'⟩ := q'
    obtain rfl : t = t' := ht
    obtain ⟨g, rfl⟩ := h.exists_smul_eq (congrArg Subtype.val hx : π p = π p')
    exact Subtype.ext (((congrArg π (hL t g p hp hp')).trans (h.map_smul g _)).symm)
  exact ⟨hq.isQuotientMap.lift f hf, fun q => congrArg Subtype.val
    (DFunLike.congr_fun (hq.isQuotientMap.lift_comp f hf) q)⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] in
/-- The simplices of `A` include by a weak equivalence in those of `V`. -/
theorem isWeakEquivalence_extSub_of_deformation
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) (hAV : A ⊆ V)
    (hLc : Continuous L)
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : P) (hp : π p ∈ V)
      (hgp : π (g • p) ∈ V), L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩))
    (hV : ∀ q, π (L q) ∈ V) (h₀ : ∀ p, L (0, p) = p.1) (h₁ : ∀ p, π (L (1, p)) ∈ A)
    (hA : ∀ q, π q.2.1 ∈ A → π (L q) ∈ A)
    (hle : extSub A ≤ extSub V := fun _ _ hσ s => hAV (hσ s)) :
    HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE hle) := by
  obtain ⟨H, hH⟩ := exists_base_deformation h hLc hL hV
  have hsurj : ∀ x : V, ∃ p : {p : P // π p ∈ V}, (⟨π p, p.2⟩ : V) = x := fun x => by
    obtain ⟨p, hp⟩ := h.surjective x.1
    exact ⟨⟨p, hp.symm ▸ x.2⟩, Subtype.ext hp⟩
  have hH₀ : ∀ x, H (0, x) = x := fun x => by
    obtain ⟨p, rfl⟩ := hsurj x
    exact Subtype.ext ((hH (0, p)).trans (congrArg π (h₀ p)))
  have hH₁ : ∀ x, (H (1, x)).1 ∈ A := fun x => by
    obtain ⟨p, rfl⟩ := hsurj x
    rw [hH (1, p)]
    exact h₁ p
  have hHA : ∀ t (x : V), x.1 ∈ A → (H (t, x)).1 ∈ A := fun t x hx => by
    obtain ⟨p, rfl⟩ := hsurj x
    rw [hH (t, p)]
    exact hA (t, p) hx
  let i : C(A, V) := ⟨fun x => ⟨x.1, hAV x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(V, A) := ⟨fun x => ⟨(H (1, x)).1, hH₁ x⟩, (continuous_subtype_val.comp
    (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let e : ContinuousMap.HomotopyEquiv A V :=
    { toFun := i
      invFun := r
      left_inv := ⟨
        { toFun := fun q => ⟨(H (σ q.1, i q.2)).1, hHA _ _ q.2.2⟩
          continuous_toFun := (continuous_subtype_val.comp (H.continuous.comp
            ((unitInterval.continuous_symm.comp continuous_fst).prodMk
              (i.continuous.comp continuous_snd)))).subtype_mk _
          map_zero_left := fun x => by
            refine Subtype.ext ?_
            show (H (σ 0, i x)).1 = _
            rw [unitInterval.symm_zero]
            rfl
          map_one_left := fun x => by
            refine Subtype.ext ?_
            show (H (σ 1, i x)).1 = _
            rw [unitInterval.symm_one, hH₀]
            rfl }⟩
      right_inv := ⟨
        { toFun := fun q => H (σ q.1, q.2)
          continuous_toFun := H.continuous.comp
            ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
          map_zero_left := fun x => by
            show H (σ 0, x) = _
            rw [unitInterval.symm_zero]
            rfl
          map_one_left := fun x => by
            show H (σ 1, x) = _
            rw [unitInterval.symm_one, hH₀]
            rfl }⟩ }
  have hw := isWeakEquivalence_extSing_map e
  have hsq : (subspaceSimplices A).hom ≫ SSet.Subcomplex.homOfLE hle =
      extSing.map e.toFun ≫ (subspaceSimplices V).hom := rfl
  rw [← Iso.eq_inv_comp] at hsq
  rw [hsq]
  exact (isWeakEquivalence_of_isIso _).comp (hw.comp (isWeakEquivalence_of_isIso _))

/-- The bordisms with classes over `A` include by a weak equivalence in those with classes over
`V`, at every index. -/
theorem isWeakEquivalence_valueSub_of_deformation
    (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p) (hAV : A ⊆ V)
    (hLc : Continuous L)
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : P) (hp : π p ∈ V)
      (hgp : π (g • p) ∈ V), L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩))
    (hV : ∀ q, π (L q) ∈ V) (h₀ : ∀ p, L (0, p) = p.1) (h₁ : ∀ p, π (L (1, p)) ∈ A)
    (hA : ∀ q, π q.2.1 ∈ A → π (L q) ∈ A) (d : Local.Index n)
    (hle : Opens.valueSub (structureClassType n P) (classesOver (overSet π hπ A)) ≤
      Opens.valueSub (structureClassType n P) (classesOver (overSet π hπ V)) :=
        Opens.valueSub_mono fun y hy => Quotient.inductionOn y (fun _ hz => hAV hz) hy) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hle).app d) :=
  isWeakEquivalence_homOfLE_classesOver (A := overSet π hπ A) (B := overSet π hπ V)
    (fun _ hp => hAV hp)
    ⟨fun q => ⟨L (q.1, ⟨q.2.1, q.2.2⟩), hV _⟩,
      (hLc.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk fun q => q.2.2))).subtype_mk _⟩
    (fun t g x => Subtype.ext (hL t g x.1 x.2 ((hπ g x.1).symm ▸ x.2)))
    (fun _ => Subtype.ext (h₀ _)) (fun _ => h₁ _) (fun _ _ hx => hA _ hx) d

/-- A class is over a set when its base point is in it. -/
theorem classesOver_overSet (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)
    (S : Set X) :
    classesOver (overSet π hπ S) = fun x => classBase π hπ x ∈ S :=
  funext fun x => Quotient.inductionOn x fun _ => rfl

/-- The comparison that is local over `A` is local over `V`. -/
theorem isLocal_overMap_of_deformation
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) (hAV : A ⊆ V)
    (hLc : Continuous L)
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : P) (hp : π p ∈ V)
      (hgp : π (g • p) ∈ V), L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩))
    (hV : ∀ q, π (L q) ∈ V) (h₀ : ∀ p, L (0, p) = p.1) (h₁ : ∀ p, π (L (1, p)) ∈ A)
    (hA : ∀ q, π q.2.1 ∈ A → π (L q) ∈ A) (hl : Local.IsLocal (overMap π h.map_smul A)) :
    Local.IsLocal (overMap π h.map_smul V) := by
  have hle : extSub A ≤ extSub V := fun _ _ hσ s => hAV (hσ s)
  have := kanComplex_extSub V
  have hZ : Local.IsLocal (Local.Sub.homOfLE (valuesOver_mono π h.map_smul hAV)) := by
    unfold valuesOver
    have key : ∀ {p q : (structureClassType n P).Value → Prop}
        (hpq : Opens.valueSub (structureClassType n P) p ≤ Opens.valueSub _ q),
        p = classesOver (overSet π h.map_smul A) → q = classesOver (overSet π h.map_smul V) →
          Local.IsLocal (Local.Sub.homOfLE hpq) := by
      rintro p q hpq rfl rfl
      exact Local.isLocal_of_levelwise fun d => isWeakEquivalence_valueSub_of_deformation h.map_smul
        hAV hLc hL hV h₀ h₁ hA d hpq
    exact key _ (classesOver_overSet h.map_smul A).symm (classesOver_overSet h.map_smul V).symm
  exact Local.Sub.isLocal_restrictMap_of_homOfLE (frameFieldMap P)
    (pointOrbitsOver_mono π hle) (valuesOver_mono π h.map_smul hAV) _ _
    (isLocal_pointOrbitsOver h hle
      (isWeakEquivalence_extSub_of_deformation h hAV hLc hL hV h₀ h₁ hA)) hZ hl

end CobordismLow

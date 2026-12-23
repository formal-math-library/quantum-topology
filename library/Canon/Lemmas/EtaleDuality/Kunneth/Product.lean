import Canon.Lemmas.EtaleDuality.Kunneth.OpenExtension

/-!
# Exterior products over finite families of schemes

Let `X` be the product of smooth schemes `X i` over an algebraically closed field, and let `U i` be
an open subscheme of `X i`, for finitely many `i`. We extend the constant étale sheaf `κ` from `U i`
to `X i`, by the derived direct image for some `i` and by zero for the others. The exterior product
of these complexes is the constant sheaf on the product of the open subschemes, extended by the
derived direct image in the first directions and then by zero in the others.

## Main results

* `EtaleDuality.EtaleComplex.nonempty_exteriorProduct_iso`: the statement above.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleComplex

/-- A product of `n + 1` schemes is the product of the first one and the product of the others. -/
theorem exists_isPullback_fan {S : Scheme.{u}} {n : ℕ} {X : Fin (n + 1) → Over S} {P : Fan X}
    (hP : IsLimit P) : ∃ (Q : Fan fun i : Fin n ↦ X i.succ) (_ : IsLimit Q) (q : P.pt ⟶ Q.pt),
      (∀ i, q ≫ Q.proj i = P.proj i.succ) ∧
        IsPullback (P.proj 0).left q.left (X 0).hom Q.pt.hom := by
  have : HasFiniteProducts (Over S) :=
    Over.ConstructProducts.over_finiteProducts_of_finiteWidePullbacks
  let Q := limit.cone (Discrete.functor fun i : Fin n ↦ X i.succ)
  let hQ : IsLimit Q := limit.isLimit _
  let q : P.pt ⟶ Q.pt := Fan.IsLimit.lift hQ fun i ↦ P.proj i.succ
  have hq (i : Fin n) : q ≫ Fan.proj Q i = P.proj i.succ := Fan.IsLimit.fac hQ _ i
  refine ⟨Q, hQ, q, hq, Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (P.proj 0) q)
    (BinaryFan.isLimitMk (fun s ↦ Fan.IsLimit.lift hP
      (Fin.cases s.fst fun i ↦ s.snd ≫ Fan.proj Q i)) (fun s ↦ Fan.IsLimit.fac hP _ 0) (fun s ↦ ?_)
        fun s m h₁ h₂ ↦ ?_)⟩
  · refine Fan.IsLimit.hom_ext hQ _ _ fun i ↦ ?_
    rw [Category.assoc, hq]
    exact Fan.IsLimit.fac hP _ i.succ
  · refine Fan.IsLimit.hom_ext hP _ _ fun i ↦ ?_
    rw [Fan.IsLimit.fac]
    cases i using Fin.cases with
    | zero => exact h₁
    | succ i => rw [← hq, reassoc_of% h₂]; rfl

variable {F : Type u} [Field F]

/-- A product of smooth noetherian schemes over a field is smooth and noetherian. -/
theorem isNoetherian_and_smooth_fan {n : ℕ} {X : Fin n → Over (Spec (.of F))}
    [∀ i, IsNoetherian (X i).left] [∀ i, Smooth (X i).hom] {P : Fan X} (hP : IsLimit P) :
    IsNoetherian P.pt.left ∧ Smooth P.pt.hom := by
  induction n with
  | zero =>
    have h : IsTerminal P.pt := .ofUniqueHom (fun _ ↦ Fan.IsLimit.lift hP nofun) fun _ _ ↦
      Fan.IsLimit.hom_ext hP _ _ nofun
    let e : P.pt ≅ Over.mk (𝟙 _) := h.uniqueUpToIso Over.mkIdTerminal
    have : IsIso P.pt.hom := by
      rw [← Over.w e.hom]
      exact inferInstanceAs (IsIso (e.hom.left ≫ 𝟙 _))
    exact ⟨isNoetherian_of_isOpenImmersion P.pt.hom, inferInstance⟩
  | succ n ih =>
    obtain ⟨Q, hQ, q, hq, sq⟩ := exists_isPullback_fan hP
    obtain ⟨_, _⟩ := ih hQ
    have : Smooth (P.proj 0).left := MorphismProperty.of_isPullback sq.flip ‹_›
    have : QuasiCompact (P.proj 0).left := MorphismProperty.of_isPullback sq.flip inferInstance
    exact ⟨isNoetherian_of_finiteType (P.proj 0).left, Over.w (P.proj 0) ▸ inferInstance⟩

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0) {κ : Type u} [Field κ] [Finite κ]
  [Algebra (ZMod ℓ) κ] {n : ℕ} {X : Fin n → Over (Spec (.of F))} [∀ i, IsNoetherian (X i).left]
  [∀ i, Smooth (X i).hom]

include hℓ

/-- The inverse image of the exterior product of extensions of the constant sheaf. -/
theorem nonempty_pull_exteriorProduct_iso {V V' : ∀ i, (X i).left.Opens}
    {E : ∀ i, EtaleComplex κ (X i).left} (hE : ∀ i, Nonempty (E i ≅ openExtension κ (V i) (V' i)))
    {P : Fan X} (hP : IsLimit P) {A A' : P.pt.left.Opens}
    (hA : ∀ x, x ∈ A ↔ ∀ i, (P.proj i).left x ∈ V i)
    (hA' : ∀ x, x ∈ A' ↔ ∀ i, (P.proj i).left x ∈ V' i) {T : Scheme.{u}} (g : T ⟶ P.pt.left) :
    Nonempty ((List.ofFn fun i ↦ (pull κ (g ≫ (P.proj i).left)).obj (E i)).foldr (· ⊗ ·) (𝟙_ _) ≅
      (pull κ g).obj (openExtension κ A A')) := by
  induction n generalizing T with
  | zero =>
    obtain rfl : A = ⊤ := by
      ext x
      simpa using (hA x).2 nofun
    obtain rfl : A' = ⊤ := by
      ext x
      simpa using (hA' x).2 nofun
    obtain ⟨a⟩ := nonempty_push_top_iso κ (X := P.pt.left)
    obtain ⟨b⟩ := nonempty_shriek_pull_top_iso κ ((push κ (⊤ : P.pt.left.Opens).ι).obj (𝟙_ _))
    exact ⟨(pullUnitIso g).symm ≪≫ (pull κ g).mapIso (b ≪≫ a).symm⟩
  | succ n ih =>
    obtain ⟨Q, hQ, q, hq, sq⟩ := exists_isPullback_fan hP
    obtain ⟨_, _⟩ := isNoetherian_and_smooth_fan hQ
    have hq' (i : Fin n) : (P.proj i.succ).left = q.left ≫ (Q.proj i).left :=
      congrArg (·.left) (hq i).symm
    have key (V : ∀ i, (X i).left.Opens) {A : P.pt.left.Opens}
        (hA : ∀ x, x ∈ A ↔ ∀ i, (P.proj i).left x ∈ V i) : ∃ B : Q.pt.left.Opens,
          (∀ x, x ∈ B ↔ ∀ i, (Q.proj i).left x ∈ V i.succ) ∧
            (P.proj 0).left ⁻¹ᵁ V 0 ⊓ q.left ⁻¹ᵁ B = A := by
      refine ⟨⟨⋂ i, (Q.proj i).left ⁻¹' V i.succ, isOpen_iInter_of_finite fun i ↦
        ((Q.proj i).left ⁻¹ᵁ V i.succ).2⟩, fun x ↦ Set.mem_iInter, ?_⟩
      ext x
      refine Iff.trans (and_congr_right fun _ ↦ Set.mem_iInter.trans (forall_congr' fun i ↦ ?_))
        (Fin.forall_fin_succ.symm.trans (hA x).symm)
      rw [hq']
      rfl
    obtain ⟨B, hB, rfl⟩ := key V hA
    obtain ⟨B', hB', rfl⟩ := key V' hA'
    obtain ⟨e⟩ := nonempty_openExtension_tensor_iso hℓ κ sq (V 0) (V' 0) B B'
    obtain ⟨e₀⟩ := hE 0
    obtain ⟨e'⟩ := ih (fun i ↦ hE i.succ) hQ hB hB' (g ≫ q.left)
    rw [List.ofFn_succ, List.foldr_cons]
    simp_rw [hq', ← Category.assoc]
    exact ⟨(((pull κ _).mapIso e₀ ≪≫ (pullComp rfl).app _) ⊗ᵢ (e' ≪≫ (pullComp rfl).app _)) ≪≫
      (pullTensorIso g _ _).symm ≪≫ (pull κ g).mapIso e⟩

open Classical in
/-- Let `X` be the product of smooth noetherian schemes `X i` over an algebraically closed field,
with open subschemes `U i`. The exterior product of the complexes `j_* κ` for `i` in `s`, and
`j_! κ` for the other `i`, for the inclusions `j` of `U i`, is the complex `j'_! j'^* j_* κ` on `X`.
Here `j` and `j'` are the inclusions of the open subschemes where the components with `i` in `s`,
and those with the other `i`, lie in `U i`. -/
theorem nonempty_exteriorProduct_iso (U : ∀ i, (X i).left.Opens) (s : Set (Fin n)) {P : Fan X}
    (hP : IsLimit P) {A A' : P.pt.left.Opens} (hA : ∀ x, x ∈ A ↔ ∀ i ∈ s, (P.proj i).left x ∈ U i)
    (hA' : ∀ x, x ∈ A' ↔ ∀ i ∉ s, (P.proj i).left x ∈ U i) :
    Nonempty ((List.ofFn fun i ↦ (pull κ (P.proj i).left).obj
      (if i ∈ s then (push κ (U i).ι).obj (𝟙_ _) else (shriek κ (U i).ι).obj (𝟙_ _))).foldr
        (· ⊗ ·) (𝟙_ _) ≅ openExtension κ A A') := by
  have hE (i : Fin n) : Nonempty ((if i ∈ s then (push κ (U i).ι).obj (𝟙_ _) else
      (shriek κ (U i).ι).obj (𝟙_ _)) ≅ openExtension κ (if i ∈ s then U i else ⊤)
        (if i ∈ s then ⊤ else U i)) := by
    split_ifs
    · obtain ⟨e⟩ := nonempty_shriek_pull_top_iso κ ((push κ (U i).ι).obj (𝟙_ _))
      exact ⟨e.symm⟩
    · obtain ⟨e⟩ := nonempty_push_top_iso κ (X := (X i).left)
      exact ⟨(shriek κ _).mapIso ((pullUnitIso _).symm ≪≫ (pull κ _).mapIso e.symm)⟩
  obtain ⟨e⟩ := nonempty_pull_exteriorProduct_iso hℓ hE hP (A := A) (A' := A')
    (fun x ↦ (hA x).trans (forall_congr' fun i ↦ by split_ifs <;> simp [*]))
    (fun x ↦ (hA' x).trans (forall_congr' fun i ↦ by split_ifs <;> simp [*])) (𝟙 _)
  simp_rw [Category.id_comp] at e
  exact ⟨e ≪≫ (((pullPushAdj κ (𝟙 _)).ofNatIsoRight (pushId κ)).leftAdjointUniq
    Adjunction.id).app _⟩

end EtaleDuality.EtaleComplex

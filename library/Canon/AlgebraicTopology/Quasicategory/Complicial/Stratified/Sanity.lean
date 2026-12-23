import Canon.AlgebraicTopology.Quasicategory.Complicial.Stratified
import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal

universe u

open CategoryTheory Limits Simplicial SSet SSet.Stratified

namespace CategoryTheory.SimplicialObject.Prestratified

section General

variable {C : Type*} [Category C] [HasFiniteCoproducts C]

/-- The canonical maps `deg_{n+1}(X) → X_{n+1}` are natural in `X`. -/
theorem degenerateι_naturality {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    X.degenerateι n ≫ f.app _ = degenerateMap f n ≫ Y.degenerateι n :=
  Sigma.hom_ext _ _ fun i ↦ by
    simp only [degenerateι, SimplicialObject.σ, colimit.ι_desc_assoc,
      Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app, NatTrans.naturality,
      degenerateMap, Sigma.ι_map_assoc, colimit.ι_desc]

/-- The forgetful functor `P(Δ)^# ⥤ P(Δ)` is faithful on maps into a stratified target. -/
theorem forget_map_injective_of_isStratified {A B : Prestratified C} (hB : B.IsStratified)
    {f g : A ⟶ B} (h : forget.map f = forget.map g) : f = g := by
  refine Hom.ext h (funext fun n ↦ ?_)
  have := hB n
  rw [← cancel_mono (B.toX n), ← f.comm_X, ← g.comm_X]
  exact congrArg (fun φ : A.X ⟶ B.X ↦ A.toX n ≫ φ.app _) h

/-- Lemma 3.3.7: maps `X^♭ ⟶ A` are the simplicial maps `X ⟶ forget.obj A`. -/
theorem bijective_forget_map_flat (X : SimplicialObject C) (A : Prestratified C) :
    Function.Bijective (fun f : flat X ⟶ A ↦ forget.map f) := by
  refine ⟨fun f g h ↦ Hom.ext h (funext fun n ↦ ?_), fun (φ : X ⟶ A.X) ↦
    ⟨⟨φ, fun n ↦ degenerateMap φ n ≫ A.fromDeg n, fun n ↦ Category.id_comp _, fun n ↦ ?_⟩, rfl⟩⟩
  · have hf : f.homE n = degenerateMap f.hom n ≫ A.fromDeg n :=
      (Category.id_comp (f.homE n)).symm.trans (f.comm_deg n)
    have hg : g.homE n = degenerateMap g.hom n ≫ A.fromDeg n :=
      (Category.id_comp (g.homE n)).symm.trans (g.comm_deg n)
    rw [hf, hg]
    exact congrArg (fun φ ↦ degenerateMap φ n ≫ A.fromDeg n) h
  · refine (degenerateι_naturality φ n).trans ?_
    change _ = (degenerateMap φ n ≫ A.fromDeg n : X.degenerateObj n ⟶ A.E n) ≫ A.toX n
    rw [Category.assoc, A.fac]

/-- Maps `A ⟶ Z^#` are the simplicial maps `forget.obj A ⟶ Z`. -/
theorem bijective_forget_map_sharp (A : Prestratified C) (Z : SimplicialObject C) :
    Function.Bijective (fun f : A ⟶ sharp Z ↦ forget.map f) := by
  refine ⟨fun f g h ↦ Hom.ext h (funext fun n ↦ ?_), fun (φ : A.X ⟶ Z) ↦
    ⟨⟨φ, fun n ↦ A.toX n ≫ φ.app _, fun n ↦ ?_, fun n ↦ (Category.comp_id _).symm⟩, rfl⟩⟩
  · have hf : f.homE n = A.toX n ≫ f.hom.app _ :=
      (Category.comp_id (f.homE n)).symm.trans (f.comm_X n).symm
    have hg : g.homE n = A.toX n ≫ g.hom.app _ :=
      (Category.comp_id (g.homE n)).symm.trans (g.comm_X n).symm
    rw [hf, hg]
    exact congrArg (fun φ : A.X ⟶ Z ↦ A.toX n ≫ φ.app _) h
  · refine ((Category.assoc _ _ _).symm.trans ?_).trans (degenerateι_naturality φ n)
    rw [A.fac]
    rfl

/-- Precomposition on maps into `Z^#` is precomposition with the underlying simplicial map. -/
theorem bijective_comp_sharp_iff {A B : Prestratified C} (g : A ⟶ B) (Z : SimplicialObject C) :
    Function.Bijective (fun k : B ⟶ sharp Z ↦ g ≫ k) ↔
      Function.Bijective (fun ψ : B.X ⟶ Z ↦ forget.map g ≫ ψ) := by
  rw [← (bijective_forget_map_sharp A Z).of_comp_iff' (fun k : B ⟶ sharp Z ↦ g ≫ k),
    ← Function.Bijective.of_comp_iff (fun ψ : B.X ⟶ Z ↦ forget.map g ≫ ψ)
      (bijective_forget_map_sharp B Z)]
  rfl

end General

/-- The canonical map `deg_{n+1}(X) → X_{n+1}` has image exactly the degenerate simplices. -/
theorem range_degenerateι (X : SSet.{u}) (n : ℕ) :
    Set.range (X.degenerateι n) = X.degenerate (n + 1) := by
  rw [SSet.degenerate_eq_iUnion_range_σ]
  ext x
  simp only [Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, z, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit (coproductIsCoproduct _) y
    exact ⟨i, z, (ConcreteCategory.congr_hom (Sigma.ι_desc (fun i : Fin (n + 1) ↦ X.σ i) i) z).symm⟩
  · rintro ⟨i, z, rfl⟩
    exact ⟨Sigma.ι (fun _ : Fin (n + 1) ↦ X _⦋n⦌) i z,
      ConcreteCategory.congr_hom (Sigma.ι_desc (fun i : Fin (n + 1) ↦ X.σ i) i) z⟩

/-- In `X^♭` the thin simplices are exactly the degenerate simplices. -/
theorem thin_flat (X : SSet.{u}) (n : ℕ) : (flat X).thin n = X.degenerate (n + 1) :=
  range_degenerateι X n

/-- In `X^#` every positive-dimensional simplex is thin. -/
theorem thin_sharp (X : SSet.{u}) (n : ℕ) : (sharp X).thin n = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ ⟨x, rfl⟩

/-- A marked simplicial set, read as a prestratified simplicial set, is stratified. -/
theorem isStratified_toPrestratified (X : Stratified.{u}) :
    (toPrestratified.obj X).IsStratified :=
  fun _ ↦ (mono_iff_injective _).2 Subtype.val_injective

/-- `Δ[0]^♭` is not stratified: the two summands `σ₀ v`, `σ₁ v` of `deg₂` have the same image. -/
theorem not_isStratified_flat_stdSimplex_zero : ¬ (flat (Δ[0] : SSet.{u})).IsStratified := by
  intro h
  have hinj := (mono_iff_injective _).1 (h 1)
  let v : (Δ[0] : SSet.{u}) _⦋1⦌ := stdSimplex.const 0 0 _
  have heq := hinj (a₁ := Sigma.ι (fun _ : Fin 2 ↦ (Δ[0] : SSet.{u}) _⦋1⦌) 0 v)
    (a₂ := Sigma.ι (fun _ : Fin 2 ↦ (Δ[0] : SSet.{u}) _⦋1⦌) 1 v)
    (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  have h2 := congrArg (Types.coproductIso (fun _ : Fin 2 ↦ (Δ[0] : SSet.{u}) _⦋1⦌)).hom heq
  simp only [Types.coproductIso_ι_comp_hom_apply] at h2
  exact absurd (congrArg Sigma.fst h2) (by decide)

/-- The thin simplices of `toPrestratified X` are the thin simplices of `X`. -/
theorem thin_toPrestratified (X : Stratified.{u}) (n : ℕ) :
    (toPrestratified.obj X).thin n = X.thin n :=
  Subtype.range_val

/-- The identity of `Δ[1]` does not lift to a map `Δ[1]^# ⟶ Δ[1]^♭`: maps preserve marking. -/
theorem not_exists_hom_sharp_flat_stdSimplex_one :
    ¬ ∃ f : sharp (Δ[1] : SSet.{u}) ⟶ flat Δ[1], f.hom = 𝟙 _ := by
  rintro ⟨f, hf⟩
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)
  have h1 : f.hom.app _ e = (flat (Δ[1] : SSet.{u})).toX 0 (f.homE 0 e) :=
    ConcreteCategory.congr_hom (f.comm_X 0) e
  rw [hf] at h1
  have h2 : e ∈ (flat (Δ[1] : SSet.{u})).thin 0 := ⟨_, h1.symm⟩
  rw [thin_flat] at h2
  exact (stdSimplex.mem_nonDegenerate_iff_strictMono e).2
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; exact (show (0 : Fin 2) < 1 by decide)) h2

end CategoryTheory.SimplicialObject.Prestratified

namespace SSet.Stratified
open CategoryTheory.SimplicialObject CategoryTheory.SimplicialObject.Prestratified

/-- `flatPlusMarked` on a map whose underlying map is a monomorphism (so preserves
non-degeneracy). -/
noncomputable def flatPlusMarkedMap {X Y : Stratified.{u}} (f : X ⟶ Y) [Mono f.hom] :
    flatPlusMarked X ⟶ flatPlusMarked Y where
  hom := f.hom
  homE n := ↾Sum.map (fun d ↦ degenerateMap f.hom n d) fun x ↦
    ⟨f.hom.app _ x.1, f.map_thin n _ x.2.1, (nonDegenerate_iff_of_mono f.hom x.1).2 x.2.2⟩
  comm_deg _ := rfl
  comm_X n := by
    ext (d | x)
    · exact ConcreteCategory.congr_hom (degenerateι_naturality f.hom n) d
    · rfl

/-- A map of `W` with monomorphic underlying map lies in `flatPlusMarkedImage W`. -/
theorem flatPlusMarkedImage_flatPlusMarkedMap (W : MorphismProperty Stratified.{u})
    {X Y : Stratified.{u}} (f : X ⟶ Y) [Mono f.hom] (hf : W f) :
    flatPlusMarkedImage W (flatPlusMarkedMap f) :=
  ⟨hf, _, rfl⟩

/-- The top simplex `0 < 1 < 2` of `Δ[2]` is thin in `Δ[2]_t`. -/
theorem triangle_mem_thinSimplex_thin :
    stdSimplex.triangle (0 : Fin 3) 1 2 (by decide) (by decide) ∈ (thinSimplex.{u} 2).thin 1 :=
  Or.inr (Set.eq_univ_of_forall fun i ↦ ⟨i, by fin_cases i <;> rfl⟩)

/-- The nondegenerate edge `0 → 1` of `Δ[2]` is not thin in `Δ[2]_t`. -/
theorem edge_not_mem_thinSimplex_thin :
    stdSimplex.edge 2 0 1 (by decide) ∉ (thinSimplex.{u} 2).thin 0 := by
  rintro (h | h)
  · exact (stdSimplex.mem_nonDegenerate_iff_strictMono _).2
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; exact (show (0 : Fin 3) < 1 by decide))
      h
  · obtain ⟨i, hi⟩ := (Set.eq_univ_iff_forall.1 h) 2
    fin_cases i
    · exact absurd hi (show (0 : Fin 3) ≠ 2 by decide)
    · exact absurd hi (show (1 : Fin 3) ≠ 2 by decide)

/-- In `Δ₊` the identity of `Δ[1]` does not lift to a map `Δ[1]_t ⟶ Δ[1]♭`. -/
theorem not_exists_hom_thinSimplex_minimal :
    ¬ ∃ f : @Quiver.Hom ThinSimplexCategory.{u} _ (1, true) (1, false), f.hom.hom = 𝟙 _ := by
  rintro ⟨f, hf⟩
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)
  have h := f.hom.map_thin 0 e (Or.inr (Set.eq_univ_of_forall fun i ↦ ⟨i, by fin_cases i <;> rfl⟩))
  rw [hf] at h
  exact (stdSimplex.mem_nonDegenerate_iff_strictMono e).2
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; exact (show (0 : Fin 2) < 1 by decide)) h

/-- In the marked horn `Λ^2_1` the edge `0 → 1` is not thin (it misses vertex `2`). -/
theorem hornEdge_not_mem_admissibleHorn_thin :
    horn.edge 2 1 0 1 (by decide) (by decide) ∉ (admissibleHorn.{u} 2 1).thin 0 := by
  rintro (h | h | ⟨j, hj, -⟩)
  · exact (stdSimplex.mem_nonDegenerate_iff_strictMono (stdSimplex.edge 2 0 1 (by decide))).2
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; exact (show (0 : Fin 3) < 1 by decide))
      h
  · obtain ⟨i, hi⟩ := h 2 (by decide)
    fin_cases i
    · exact absurd hi (show (0 : Fin 3) ≠ 2 by decide)
    · exact absurd hi (show (1 : Fin 3) ≠ 2 by decide)
  · exact hj

/-- Gepner–Heine's inner complicial horn extensions are among Riehl–Verity's. -/
theorem innerComplicialHornExtensions_le :
    innerComplicialHornExtensions.{u} ≤ complicialHornExtensions := by
  rintro _ _ _ ⟨p⟩
  exact MorphismProperty.ofHoms.mk (⟨p.1 + 1, p.2.succ.castSucc⟩ : (n : ℕ) × Fin (n + 2))

/-- `Δ[0]_t = Δ[0]♭`: `Δ[0]` has no non-degenerate positive-dimensional simplex, so its top
simplex (a vertex) adds nothing to the minimal marking. -/
theorem thin_thinSimplex_zero : (thinSimplex.{u} 0).thin = (minimal (Δ[0] : SSet.{u})).thin := by
  funext m
  ext x
  refine ⟨fun hx ↦ hx.elim id fun _ ↦ ?_, Or.inl⟩
  by_contra hnd
  have hm := (stdSimplex.mem_nonDegenerate_iff_strictMono x).1 hnd
    (Fin.zero_lt_one : (0 : Fin (m + 2)) < 1)
  exact absurd (Fin.lt_def.1 hm) (by omega)

/-- The face `{0, 1, 2}` of the horn `Λ[3, 1]` contains `{0, 1, 2} = {k - 1, k, k + 1}` and is thin
in the marked horn `Λ^3_1`. -/
theorem triangle_mem_admissibleHorn_thin :
    (⟨stdSimplex.triangle (0 : Fin 4) 1 2 (by decide) (by decide),
      (mem_horn_iff_notMem_range _ 1).2 ⟨3, by decide, by
        rintro ⟨a, ha⟩; fin_cases a <;> exact absurd ha (by decide)⟩⟩ :
        (Λ[3, 1] : SSet.{u}) _⦋2⦌) ∈ (admissibleHorn.{u} 3 1).thin 1 :=
  Or.inr (Or.inl fun i hi ↦ by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact absurd hi (by decide))

/-- Degenerate case: the marked horn `Λ^1_0` is the vertex `0`, all of whose positive-dimensional
simplices are degenerate, so all of them are thin. -/
theorem thin_admissibleHorn_one_zero (n : ℕ) : (admissibleHorn.{u} 1 0).thin n = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ Or.inl ?_
  by_contra hnd
  have hm := (stdSimplex.mem_nonDegenerate_iff_strictMono x.1).1 hnd
    (Fin.zero_lt_one : (0 : Fin (n + 2)) < 1)
  obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range x.1 0).1 x.2
  obtain rfl : j = 1 := by
    fin_cases j
    · exact absurd rfl hj0
    · rfl
  refine hj ⟨1, Fin.ext ?_⟩
  have h1 := Fin.lt_def.1 hm
  rw [Fin.val_one]
  omega

end SSet.Stratified

namespace CategoryTheory.SimplicialObject.Prestratified

/-- The thin `2`-simplex `Δ[2]_t` (Gepner–Heine, Notation 3.3.11) as a prestratified simplicial
set: `X = Δ[2]`, `E_{n+1}` its thin `(n + 1)`-simplices (degenerate ones and the top simplex). (Gepner–Heine, Notation 3.3.11, `(Δ^n)^t` at `n = 2`).
Catalogue: ht-def-prestratified-simplicial-set. -/
noncomputable def thinTwo : Prestratified (Type u) :=
  toPrestratified.obj (thinSimplex.{u} 2)

/-- The top simplex of `Δ[2]` is thin in `thinTwo`, while the edge `0 → 1` is not. -/
theorem thinTwo_thin :
    stdSimplex.triangle (0 : Fin 3) 1 2 (by decide) (by decide) ∈ thinTwo.{u}.thin 1 ∧
      stdSimplex.edge 2 0 1 (by decide) ∉ thinTwo.{u}.thin 0 := by
  simp only [thinTwo, thin_toPrestratified]
  exact ⟨triangle_mem_thinSimplex_thin, edge_not_mem_thinSimplex_thin⟩

/-- The canonical map `Δ[1]^♭ ⟶ Δ[1]^#` (Gepner–Heine, Notation 3.3.6): the identity of `Δ[1]`,
sending a degenerate `(n + 1)`-simplex summand to its image in `Δ[1]_{n+1}`. (Gepner–Heine, Notation 3.3.6 and
Lemma 3.3.7, `X^♭ → X^#` at `X = Δ[1]`).
Catalogue: ht-con-category-of-prestratified-simplicial-spaces-p. -/
noncomputable def flatToSharpOne : Hom (flat (Δ[1] : SSet.{u})) (sharp Δ[1]) where
  hom := 𝟙 _
  homE n := (Δ[1] : SSet.{u}).degenerateι n
  comm_deg n := by
    simp only [flat, sharp, Category.id_comp]
    rw [show degenerateMap (𝟙 (Δ[1] : SSet.{u})) n = 𝟙 _ by
      simp only [degenerateMap, NatTrans.id_app, Sigma.map_id], Category.id_comp]
  comm_X n := by simp only [flat, sharp, NatTrans.id_app, Category.comp_id]

/-- `flatToSharpOne` is not an isomorphism on marked edges: `E₁` of `Δ[1]^♭` misses the edge
`0 → 1`, which is marked in `Δ[1]^#`. -/
theorem flatToSharpOne_homE_not_surjective :
    ¬ Function.Surjective (flatToSharpOne.{u}.homE 0) := by
  rintro hs
  obtain ⟨y, hy⟩ := hs (stdSimplex.edge 1 0 1 (by decide))
  have h : stdSimplex.edge 1 0 1 (by decide) ∈ (flat (Δ[1] : SSet.{u})).thin 0 := ⟨y, hy⟩
  rw [thin_flat] at h
  exact (stdSimplex.mem_nonDegenerate_iff_strictMono _).2
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; exact (show (0 : Fin 2) < 1 by decide)) h

/-- Remark 3.3.30: the maximally marked nerve of a small category is complicial. -/
theorem test_isComplicial_sharp_nerve (D : Type u) [SmallCategory D] :
    (sharp (nerve D)).IsComplicial := by
  rintro _ _ _ ⟨hf, g, hg⟩
  rw [bijective_comp_sharp_iff]
  change Function.Bijective fun ψ ↦ Prestratified.Hom.hom g ≫ ψ
  rw [hg]
  rcases hf with hf | hf
  · unfold innerComplicialHornExtensions at hf
    obtain ⟨p⟩ := hf
    have h0 : (0 : Fin (p.1 + 3)) < p.2.succ.castSucc := Fin.castSucc_pos (Fin.succ_pos _)
    have hn : p.2.succ.castSucc < Fin.last (p.1 + 2) := Fin.castSucc_lt_last _
    refine ⟨fun ψ₁ ψ₂ h ↦ ?_, fun σ₀ ↦ ?_⟩
    · apply SSet.yonedaEquiv.injective
      apply (IsStrictSegal.segal (X := nerve D) (p.1 + 2)).1
      apply Path.ext'
      intro j
      have key : ∀ ψ : Δ[p.1 + 2] ⟶ nerve D, ((nerve D).spine _ (SSet.yonedaEquiv ψ)).arrow j =
          (Λ[p.1 + 2, p.2.succ.castSucc].ι ≫ ψ).app _ ((horn.spineId _ h0 hn).arrow j) := by
        intro ψ
        change _ = ψ.app _ (((horn.spineId _ h0 hn).map Λ[p.1 + 2, _].ι).arrow j)
        rw [horn.spineId_map_hornInclusion]
        exact (ConcreteCategory.congr_hom (ψ.naturality _) _).symm
      exact (key ψ₁).trans ((congrArg
        (fun φ : (Λ[p.1 + 2, p.2.succ.castSucc] : SSet.{u}) ⟶ nerve D ↦
          φ.app _ ((horn.spineId _ h0 hn).arrow j)) h).trans (key ψ₂).symm)
    · obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn σ₀
      exact ⟨σ, hσ.symm⟩
  · unfold complicialThinnessExtensions at hf
    obtain ⟨p⟩ := hf
    change Function.Bijective fun ψ ↦ 𝟙 _ ≫ ψ
    simp only [Category.id_comp]
    exact Function.bijective_id

/-- `Λ[2, 1]^♭` (a simplicial set embedded by `(−)^♭`, with no composite) is not complicial: the
identity of `Λ[2, 1]` does not extend along the inner horn extension `Λ^2_1 ↪ Δ^2_1`. -/
theorem not_isComplicial_flat_horn : ¬ (flat (Λ[2, 1] : SSet.{u})).IsComplicial := by
  intro h
  have hE : ∀ n, ((admissibleHorn.{u} 2 1).thin n ∩
      (Λ[2, 1] : SSet.{u}).nonDegenerate (n + 1) : Set _) → False := by
    rintro n ⟨x, hx, hnd⟩
    rcases hx with hx | hx | ⟨j, hj, -⟩
    · exact hnd ((degenerate_iff_of_mono Λ[2, 1].ι x).1 hx)
    · obtain ⟨j, hj1, hj⟩ := (mem_horn_iff_notMem_range x.1 1).1 x.2
      refine hj (hx j ?_)
      fin_cases j
      · exact Or.inl rfl
      · exact absurd rfl hj1
      · exact Or.inr (Or.inr rfl)
    · exact hj
  have hd : ∀ n, degenerateMap (𝟙 (Λ[2, 1] : SSet.{u})) n = 𝟙 _ := fun n ↦ by
    simp only [degenerateMap, NatTrans.id_app, Sigma.map_id]
  let r : flatPlusMarked (admissibleHorn.{u} 2 1) ⟶ flat (Λ[2, 1] : SSet.{u}) :=
    ⟨𝟙 _, fun n ↦ ↾Sum.elim id fun x ↦ (hE n x).elim, fun n ↦ by
      change _ = degenerateMap (𝟙 (Λ[2, 1] : SSet.{u})) n ≫ 𝟙 _
      rw [hd]; rfl, fun n ↦ by
      ext (d | x)
      · rfl
      · exact (hE n x).elim⟩
  have : Mono ((admissibleSimplex.{u} 2 1).restrictι Λ[2, 1]).hom :=
    inferInstanceAs (Mono Λ[2, 1].ι)
  have hmem := flatPlusMarkedImage_flatPlusMarkedMap
    (innerComplicialHornExtensions ⊔ complicialThinnessExtensions)
    ((admissibleSimplex.{u} 2 1).restrictι Λ[2, 1])
    (Or.inl (MorphismProperty.ofHoms.mk (⟨0, 0⟩ : (n : ℕ) × Fin (n + 1))))
  obtain ⟨g, hg⟩ := (h _ hmem).2 r
  have hr : Λ[2, 1].ι ≫ Prestratified.Hom.hom g = 𝟙 _ := congrArg Prestratified.Hom.hom hg
  let top : (Δ[2] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let s := (g.hom.app _ top : (Λ[2, 1] : SSet.{u}) _⦋2⦌)
  have hv : ∀ j : Fin 3, s.1 j = j := by
    intro j
    let v : (Λ[2, 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.const 2 j _, by
      rw [horn_obj_zero]; trivial⟩
    have h1 : g.hom.app _ (Λ[2, 1].ι.app _ v) = v :=
      ConcreteCategory.congr_hom (congrArg (fun φ ↦ NatTrans.app φ _) hr) v
    have h2 : Λ[2, 1].ι.app _ v =
        (Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op top := rfl
    rw [h2] at h1
    have h3 : (Λ[2, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op s = v :=
      (ConcreteCategory.congr_hom (g.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op)
        top).symm.trans h1
    exact congrArg (fun y : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ y.1 0) h3
  obtain ⟨j, -, hj⟩ := (mem_horn_iff_notMem_range s.1 1).1 s.2
  exact hj ⟨j, hv j⟩

/-- The identity of `Δ[n]`, read as the map from `Δ[n]` flat plus its thin non-degenerate
simplices to its stratified image. -/
noncomputable def flatPlusMarkedToPrestratified (X : Stratified.{u}) :
    flatPlusMarked X ⟶ toPrestratified.obj X where
  hom := 𝟙 _
  homE n := ↾Sum.elim (fun d ↦ (toPrestratified.obj X).fromDeg n d) fun x ↦ ⟨x.1, x.2.1⟩
  comm_deg n := by
    change _ = degenerateMap (𝟙 X.toSSet) n ≫ _
    rw [show degenerateMap (𝟙 X.toSSet) n = 𝟙 _ by
      simp only [degenerateMap, NatTrans.id_app, Sigma.map_id]]
    exact (Category.id_comp _).symm
  comm_X n := by
    ext (d | x) <;> rfl

/-- `Δ_0[2]'` (edge `12` not thin) is not complicial: it is not local for the thinness extension
`Δ_0[2]' ⟶ Δ_0[2]''`. -/
theorem not_isComplicial_admissibleSimplex_two_zero :
    ¬ (toPrestratified.obj (admissibleSimplex.{u} 2 0
      {j | (j : ℕ) + 1 = ((0 : Fin 3) : ℕ) ∨ (j : ℕ) = ((0 : Fin 3) : ℕ) + 1})).IsComplicial := by
  intro h
  let j : admissibleSimplex.{u} 2 0
      {j | (j : ℕ) + 1 = ((0 : Fin 3) : ℕ) ∨ (j : ℕ) = ((0 : Fin 3) : ℕ) + 1} ⟶
      admissibleSimplex.{u} 2 0 Set.univ :=
    ⟨𝟙 _, fun _ _ h ↦ Or.imp_right (Or.imp_right fun ⟨j, _, hj⟩ ↦ ⟨j, trivial, hj⟩) h⟩
  have : Mono j.hom := inferInstanceAs (Mono (𝟙 _))
  obtain ⟨g, hg⟩ := (h _ (flatPlusMarkedImage_flatPlusMarkedMap _ j
    (Or.inr (MorphismProperty.ofHoms.mk (⟨0, 0⟩ : (n : ℕ) × Fin (n + 3)))))).2
      (flatPlusMarkedToPrestratified _)
  have hhom : 𝟙 _ ≫ g.hom = 𝟙 _ := congrArg Hom.hom hg
  rw [Category.id_comp] at hhom
  let e : (Δ[2] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 2 1 2 (by decide)
  have hnd : e ∈ (Δ[2] : SSet.{u}).nonDegenerate 1 :=
    (stdSimplex.mem_nonDegenerate_iff_strictMono e).2
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; exact (show (1 : Fin 3) < 2 by decide))
  have hr : Set.range e = {0}ᶜ := by
    ext i
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact (show (1 : Fin 3) ≠ 0 by decide)
      · exact (show (2 : Fin 3) ≠ 0 by decide)
    · intro hi
      fin_cases i
      · exact absurd rfl hi
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have ht : e ∈ (admissibleSimplex.{u} 2 0 Set.univ).thin 0 := Or.inr (Or.inr ⟨0, trivial, hr⟩)
  let x : (flatPlusMarked (admissibleSimplex.{u} 2 0 Set.univ)).E 0 := Sum.inr ⟨e, ht, hnd⟩
  have hv : e = (g.homE 0 x).1 := by
    have := ConcreteCategory.congr_hom (g.comm_X 0) x
    rw [hhom] at this
    exact this
  have hs := (g.homE 0 x).2
  rw [← hv] at hs
  rcases hs with hs | hs | ⟨j, hj, hje⟩
  · exact hnd hs
  · obtain ⟨a, ha⟩ := hs 0 (Or.inr (Or.inl rfl))
    fin_cases a
    · exact absurd ha (show (1 : Fin 3) ≠ 0 by decide)
    · exact absurd ha (show (2 : Fin 3) ≠ 0 by decide)
  · have h1 : (1 : Fin 3) ∈ Set.range e := ⟨0, rfl⟩
    rw [hje] at h1
    rcases hj with hj | hj
    · omega
    · exact h1 (Fin.ext (by rw [hj]; decide))

/-- In Gepner–Heine's `Δ₊` the identity of `Δ[1]` does not lift to a map `(Δ^1)^t ⟶ Δ^1`: the
top edge is marked in `(Δ^1)^t` and not in `Δ[1]^♭`. -/
theorem not_exists_hom_markedSimplex_flat :
    ¬ ∃ f : @Quiver.Hom MarkedSimplexCategory.{u} _ (1, true) (1, false), f.hom.hom = 𝟙 _ := by
  rintro ⟨f, hf⟩
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)
  have hnd : e ∈ (Δ[1] : SSet.{u}).nonDegenerate 1 :=
    (stdSimplex.mem_nonDegenerate_iff_strictMono e).2
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; exact (show (0 : Fin 2) < 1 by decide))
  have ht : e ∈ (thinSimplex.{u} 1).thin 0 :=
    Or.inr (Set.eq_univ_of_forall fun i ↦ ⟨i, by fin_cases i <;> rfl⟩)
  let x : (flatPlusMarked (thinSimplex.{u} 1)).E 0 := Sum.inr ⟨e, ht, hnd⟩
  have h1 : f.hom.hom.app _ e = (flat (Δ[1] : SSet.{u})).toX 0 (f.hom.homE 0 x) :=
    ConcreteCategory.congr_hom (f.hom.comm_X 0) x
  rw [hf] at h1
  have h2 : e ∈ (flat (Δ[1] : SSet.{u})).thin 0 := ⟨_, h1.symm⟩
  rw [thin_flat] at h2
  exact hnd h2

/-- In Gepner–Heine's `Δ₊` there is a map `(Δ^1)^t ⟶ Δ^0` (its marked edge goes to a degenerate
edge), unlike `Hom(toPrestratified.obj Δ[1]_t, Δ[0]^♭) = ∅` for the stratified image. -/
theorem nonempty_hom_markedSimplex_one_zero :
    Nonempty (@Quiver.Hom MarkedSimplexCategory.{u} _ (1, true) (0, false)) := by
  have hΔ : ∀ {m : ℕ} (a b : (Δ[0] : SSet.{u}) _⦋m⦌), a = b := fun a b ↦
    stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨φ⟩ : Nonempty ((Δ[1] : SSet.{u}) ⟶ Δ[0]) :=
    ⟨SSet.yonedaEquiv.symm (stdSimplex.const 0 0 _)⟩
  let f : flatPlusMarked (thinSimplex.{u} 1) ⟶ flat (Δ[0] : SSet.{u}) :=
    ⟨φ, fun n ↦ ↾Sum.elim (fun d ↦ degenerateMap φ n d) fun _ ↦
      Sigma.ι (fun _ : Fin (n + 1) ↦ (Δ[0] : SSet.{u}) _⦋n⦌) 0 (stdSimplex.const 0 0 _),
      fun _ ↦ rfl, fun n ↦ by
        ext (d | x)
        · exact ConcreteCategory.congr_hom (degenerateι_naturality φ n) d
        · exact hΔ _ _⟩
  exact ⟨⟨f⟩⟩

end CategoryTheory.SimplicialObject.Prestratified

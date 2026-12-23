import Canon.AlgebraicTopology.Quasicategory.Complicial.Marked
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

universe u

open CategoryTheory Simplicial MorphismProperty Opposite

namespace SSet.Stratified

/-- The empty marked simplicial set. -/
abbrev emptyStratified : Stratified.{u} := minimal ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- The identity of `X` as a map `X♭ ⟶ X♯`. -/
def flatToSharp (X : SSet.{u}) : minimal X ⟶ maximal X := ⟨𝟙 X, fun _ _ _ ↦ trivial⟩

/-- Every simplicial map `X ⟶ Y` underlies a marked map `X♭ ⟶ Y` (degenerate simplices are thin). -/
theorem exists_minimal_hom (X : SSet.{u}) (Y : Stratified.{u}) (f : X ⟶ Y.toSSet) :
    ∃ g : minimal X ⟶ Y, g.hom = f :=
  ⟨⟨f, fun n _ hx ↦ Y.degenerate_subset n (degenerate_app_apply hx f)⟩, rfl⟩

/-- The nondegenerate edge of `Δ[1]` is thin in `Δ[1]♯` but not in `Δ[1]♭`: no marked map
`Δ[1]♯ ⟶ Δ[1]♭` lies over the identity. -/
theorem not_exists_maximal_hom_minimal_stdSimplex_one :
    ¬ ∃ f : maximal (Δ[1] : SSet.{u}) ⟶ minimal Δ[1], f.hom = 𝟙 _ := by
  rintro ⟨f, hf⟩
  have h := f.map_thin 0 (stdSimplex.edge 1 0 1 (by decide)) trivial
  rw [hf] at h
  change stdSimplex.edge 1 0 1 (by decide) ∈ (Δ[1] : SSet.{u}).degenerate 1 at h
  rw [mem_degenerate_iff_notMem_nonDegenerate, stdSimplex.mem_nonDegenerate_iff_strictMono] at h
  exact h (by rw [Fin.strictMono_iff_lt_succ]; decide)

/-- The inclusion of a regular marked simplicial subset is a regular inclusion. -/
theorem regularInclusions_restrictι (X : Stratified.{u}) (A : X.toSSet.Subcomplex) :
    regularInclusions (X.restrictι A) :=
  ⟨inferInstanceAs (Mono A.ι), fun _ _ h ↦ h⟩

/-- The identity `Δ[1]♭ ⟶ Δ[1]♯` is an entire inclusion and not a regular one. -/
theorem entireInclusions_flatToSharp_not_regular :
    entireInclusions (flatToSharp (Δ[1] : SSet.{u})) ∧
      ¬ regularInclusions (flatToSharp (Δ[1] : SSet.{u})) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 _)), fun ⟨_, h⟩ ↦ ?_⟩
  have h' := h 0 (stdSimplex.edge 1 0 1 (by decide)) trivial
  change stdSimplex.edge 1 0 1 (by decide) ∈ (Δ[1] : SSet.{u}).degenerate 1 at h'
  rw [mem_degenerate_iff_notMem_nonDegenerate, stdSimplex.mem_nonDegenerate_iff_strictMono] at h'
  exact h' (by rw [Fin.strictMono_iff_lt_succ]; decide)

/-- The complicial horn extension `Λ_0[2] ↪ Δ_0[2]` is not an entire inclusion. -/
theorem not_entireInclusions_restrictι_horn :
    ¬ entireInclusions ((admissibleSimplex.{u} 2 0).restrictι Λ[2, 0]) := by
  intro h
  have h' : IsIso (Λ[2, 0].ι : (Λ[2, 0] : SSet.{u}) ⟶ Δ[2]) := h
  have htop : Λ[2, 0] = ⊤ := (Subfunctor.eq_top_iff_isIso (G := Λ[2, 0])).2 h'
  have hmem : stdSimplex.objEquiv.{u}.symm (𝟙 ⦋2⦌) ∈ Λ[2, 0].obj (op ⦋2⦌) := by
    rw [htop]
    simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ]
  exact SSet.objEquiv_symm_notMem_horn_of_isIso.{u} 0 (𝟙 ⦋2⦌) hmem

/-- Test (Example D.1.8(i)): `Δ_0[1]` and `Δ_1[1]` are the maximally marked `Δ[1]♯`. -/
theorem admissibleSimplex_one_thin_eq_univ (k : Fin 2) (m : ℕ) :
    (admissibleSimplex.{u} 1 k).thin m = Set.univ := by
  refine Set.eq_univ_of_forall fun (x : (Δ[1] : SSet.{u}) _⦋m + 1⦌) ↦ ?_
  by_cases hx : StrictMono x
  · refine Or.inr (Or.inl fun i _hi ↦ ?_)
    clear _hi
    have h01 : x 0 < x 1 := hx Fin.zero_lt_one
    have key : ∀ a b c : Fin 2, a < b → c = a ∨ c = b := by decide
    rcases key _ _ i h01 with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · exact Or.inl ((mem_degenerate_iff_notMem_nonDegenerate _ _).2
      (by rwa [stdSimplex.mem_nonDegenerate_iff_strictMono]))

/-- In `Δ_1[2]` the top simplex is thin and no nondegenerate edge is thin. -/
theorem admissibleSimplex_two_one :
    yonedaEquiv (𝟙 (Δ[2] : SSet.{u})) ∈ (admissibleSimplex.{u} 2 1).thin 1 ∧
      ∀ x ∈ (Δ[2] : SSet.{u}).nonDegenerate 1, x ∉ (admissibleSimplex.{u} 2 1).thin 0 := by
  refine ⟨Or.inr (Or.inl fun i _ ↦ ⟨i, rfl⟩), fun x hx h ↦ ?_⟩
  rcases h with h | h | ⟨j, hj, -⟩
  · exact hx h
  · obtain ⟨a, ha⟩ := h 0 (by decide)
    obtain ⟨b, hb⟩ := h 1 (by decide)
    obtain ⟨c, hc⟩ := h 2 (by decide)
    have key : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
    rcases key a b c with rfl | rfl | rfl
    · exact absurd (ha.symm.trans hb) (by decide)
    · exact absurd (ha.symm.trans hc) (by decide)
    · exact absurd (hb.symm.trans hc) (by decide)
  · exact hj

/-- Every complicial horn extension is a regular inclusion. -/
theorem complicialHornExtensions_le_regularInclusions :
    complicialHornExtensions.{u} ≤ regularInclusions := by
  rintro _ _ _ ⟨p⟩
  exact regularInclusions_restrictι _ _

/-- The codomain of every complicial horn extension has a nondegenerate thin simplex (its top
simplex, thin in `Δ_k[n]`): the target carries the admissible marking, not the minimal one. -/
theorem complicialHornExtensions_exists_thin_nonDegenerate {A B : Stratified.{u}} (j : A ⟶ B)
    (hj : complicialHornExtensions j) :
    ∃ (m : ℕ) (x : B.toSSet _⦋m + 1⦌), x ∈ B.toSSet.nonDegenerate (m + 1) ∧ x ∈ B.thin m := by
  rcases hj with ⟨⟨n, k⟩⟩
  refine ⟨n, yonedaEquiv (𝟙 (Δ[n + 1] : SSet.{u})), ?_, Or.inr (Or.inl fun i _ ↦ ⟨i, rfl⟩)⟩
  change yonedaEquiv (𝟙 (Δ[n + 1] : SSet.{u})) ∈ (Δ[n + 1] : SSet.{u}).nonDegenerate (n + 1)
  rw [stdSimplex.mem_nonDegenerate_iff_strictMono]
  exact strictMono_id

/-- Every complicial thinness extension is an entire inclusion. -/
theorem complicialThinnessExtensions_le_entireInclusions :
    complicialThinnessExtensions.{u} ≤ entireInclusions := by
  rintro _ _ _ ⟨p⟩
  exact inferInstanceAs (IsIso (𝟙 _))

/-- A complicial thinness extension makes at most one simplex newly thin (the `k`-th face). -/
theorem complicialThinnessExtensions_newly_thin_unique {A B : Stratified.{u}} (j : A ⟶ B)
    (hj : complicialThinnessExtensions j) (m : ℕ) (x y : A.toSSet _⦋m + 1⦌)
    (hx : j.hom.app _ x ∈ B.thin m ∧ x ∉ A.thin m)
    (hy : j.hom.app _ y ∈ B.thin m ∧ y ∉ A.thin m) : x = y := by
  rcases hj with ⟨⟨n, k⟩⟩
  have key : ∀ z : (Δ[n + 2] : SSet.{u}) _⦋m + 1⦌,
      z ∈ (admissibleSimplex.{u} (n + 2) k Set.univ).thin m →
      z ∉ (admissibleSimplex.{u} (n + 2) k {j | (j : ℕ) + 1 = k ∨ (j : ℕ) = k + 1}).thin m →
      StrictMono z ∧ Set.range z = {k}ᶜ := by
    rintro z (h | h | ⟨i, -, hi⟩) hn
    · exact absurd (Or.inl h) hn
    · exact absurd (Or.inr (Or.inl h)) hn
    · refine ⟨?_, ?_⟩
      · rw [← stdSimplex.mem_nonDegenerate_iff_strictMono]
        exact fun h ↦ hn (Or.inl h)
      · obtain rfl : i = k := by
          by_contra hik
          by_cases h' : (i : ℕ) + 1 = k ∨ (i : ℕ) = k + 1
          · exact hn (Or.inr (Or.inr ⟨i, h', hi⟩))
          · refine hn (Or.inr (Or.inl fun l hl ↦ ?_))
            rw [hi, Set.mem_compl_singleton_iff]
            rintro rfl
            rcases hl with hl | hl | hl
            · exact h' (Or.inl hl)
            · exact hik hl
            · exact h' (Or.inr hl)
        exact hi
  obtain ⟨hxs, hxr⟩ := key x hx.1 hx.2
  obtain ⟨hys, hyr⟩ := key y hy.1 hy.2
  exact stdSimplex.ext _ _ (congrFun ((hxs.range_inj hys).1 (hxr.trans hyr.symm)))

/-- A complicial thinness extension makes some simplex newly thin (the `k`-th face); with
`complicialThinnessExtensions_newly_thin_unique`, exactly one. -/
theorem complicialThinnessExtensions_exists_newly_thin {A B : Stratified.{u}} (j : A ⟶ B)
    (hj : complicialThinnessExtensions j) :
    ∃ (m : ℕ) (x : A.toSSet _⦋m + 1⦌), x ∉ A.thin m ∧ j.hom.app _ x ∈ B.thin m := by
  rcases hj with ⟨⟨n, k⟩⟩
  let x : (Δ[n + 2] : SSet.{u}) _⦋n + 1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.δ k)
  have hr : Set.range x = {k}ᶜ := Fin.range_succAbove k
  refine ⟨n, x, ?_, Or.inr (Or.inr ⟨k, trivial, hr⟩)⟩
  rintro (h | h | ⟨i, hi, hi'⟩)
  · rw [mem_degenerate_iff_notMem_nonDegenerate, stdSimplex.mem_nonDegenerate_iff_strictMono] at h
    exact h (Fin.strictMono_succAbove k)
  · have hk : k ∈ Set.range x := h k (Or.inr (Or.inl rfl))
    rw [hr] at hk
    exact hk rfl
  · rw [hr, compl_inj_iff, Set.singleton_eq_singleton_iff] at hi'
    subst hi'
    change (k : ℕ) + 1 = k ∨ (k : ℕ) = k + 1 at hi
    omega

/-- The complicial horn and thinness extensions are marked anodyne extensions. -/
theorem le_markedAnodyneExtensions :
    complicialHornExtensions.{u} ≤ markedAnodyneExtensions ∧
      complicialThinnessExtensions.{u} ≤ markedAnodyneExtensions := by
  have h : elementaryMarkedAnodyneExtensions.{u} ≤ markedAnodyneExtensions :=
    (le_coproducts _).trans ((le_pushouts _).trans (le_transfiniteCompositions _))
  exact ⟨le_sup_left.trans h, le_sup_right.trans h⟩

/-- Marked anodyne extensions lift against complicial isofibrations (Lemma C.2.3 in this case). -/
theorem markedAnodyneExtensions_hasLiftingProperty {A B X Y : Stratified.{u}} (i : A ⟶ B)
    (p : X ⟶ Y) (hi : markedAnodyneExtensions i) (hp : complicialIsofibrations p) :
    HasLiftingProperty i p :=
  transfiniteCompositions_pushouts_coproducts_le_llp_rlp _ _ hi _ hp.2.2

/-- Every isomorphism, in particular every identity, is a marked anodyne extension: a transfinite
composite of shape `Fin 1`, transported to `Shrink (Fin 1) : Type u`. -/
theorem isomorphisms_le_markedAnodyneExtensions :
    isomorphisms Stratified.{u} ≤ markedAnodyneExtensions := by
  intro X Y f (hf : IsIso f)
  have h := ((TransfiniteCompositionOfShape.id
    (coproducts.{u} elementaryMarkedAnodyneExtensions).pushouts X).ofOrderIso
      (orderIsoShrink.{u} (Fin 1)).symm).mem
  have h' := RespectsIso.postcomp _ f _ h
  rw [Category.id_comp] at h'
  exact transfiniteCompositionsOfShape_le_transfiniteCompositions _ _ _ h'

/-- The empty marked simplicial set is complicial: every generator has an inhabited domain. -/
theorem isComplicial_empty : emptyStratified.{u}.IsComplicial := by
  rintro A B j (⟨⟨n, k⟩⟩ | ⟨⟨n, k⟩⟩) f
  · let v : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm k, (mem_horn_iff_notMem_range _ _).2
        ⟨k.succAbove 0, Fin.succAbove_ne _ _, fun ⟨_, ha⟩ ↦ Fin.succAbove_ne k 0 ha.symm⟩⟩
    exact absurd (f.hom.app (op ⦋0⦌) v).2
      (by simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false,
        not_false_eq_true])
  · exact absurd (f.hom.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[n + 2] : SSet.{u}) _⦋0⦌)).2
      (by simp only [Subfunctor.bot_obj, Set.bot_eq_empty, stdSimplex.obj₀Equiv_symm_apply,
        Set.mem_empty_iff_false, not_false_eq_true])

/-- The terminal marked simplicial set `Δ[0]♯` is complicial, and its identity is a complicial
isofibration. -/
theorem complicialIsofibrations_id_maximal_stdSimplex_zero :
    complicialIsofibrations (𝟙 (maximal (Δ[0] : SSet.{u}))) := by
  have h : (maximal (Δ[0] : SSet.{u})).IsComplicial := fun _ B j _ f ↦
    ⟨⟨stdSimplex.isTerminalObj₀.from B.toSSet, fun _ _ _ ↦ trivial⟩,
      Hom.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exact ⟨h, h, fun _ _ _ _ ↦ inferInstance⟩

/-- `Δ[1]♯` is not complicial: the outer horn `Λ_0[2]` with edges `0 → 1` and `0 → 0` has no
filler, since the thin edge `0 → 1` of `Δ[1]♯` is not invertible. -/
theorem not_isComplicial_maximal_stdSimplex_one : ¬ (maximal (Δ[1] : SSet.{u})).IsComplicial := by
  intro hX
  have w : stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u}) = stdSimplex.δ (1 : Fin 2) ≫
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
    rw [Category.comp_id, stdSimplex.δ_one_eq_const, comp_const]
  let f : (admissibleSimplex.{u} 2 0).restrict Λ[2, 0] ⟶ maximal Δ[1] :=
    ⟨horn₂₀.isPushout.desc _ _ w, fun _ _ _ ↦ trivial⟩
  obtain ⟨g, hg⟩ := hX ((admissibleSimplex.{u} 2 0).restrictι Λ[2, 0])
    (Or.inl (ofHoms.mk (f := fun p : (n : ℕ) × Fin (n + 2) ↦
      (admissibleSimplex.{u} (p.1 + 1) p.2).restrictι Λ[p.1 + 1, p.2]) ⟨1, 0⟩)) f
  obtain ⟨φ, hφ⟩ : ∃ φ : (Δ[2] : SSet.{u}) ⟶ Δ[1], φ = g.hom := ⟨_, rfl⟩
  have H : Λ[2, 0].ι ≫ φ = horn₂₀.isPushout.desc _ _ w := by
    subst hφ
    exact congrArg Hom.hom hg
  have e₂ : stdSimplex.δ (2 : Fin 3) ≫ φ = 𝟙 _ := by
    have := horn₂₀.isPushout.inl_desc _ _ w
    rw [← H, ← Category.assoc] at this
    simpa only [Nat.reduceAdd, Fin.isValue, horn.ι_ι] using this
  have e₁ : stdSimplex.δ (1 : Fin 3) ≫ φ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    have := horn₂₀.isPushout.inr_desc _ _ w
    rw [← H, ← Category.assoc] at this
    simpa only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, horn.ι_ι] using this
  have a₁ : yonedaEquiv φ 1 = 1 := by
    have := congrArg yonedaEquiv e₂
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact DFunLike.congr_fun this 1
  have a₂ : yonedaEquiv φ 2 = 0 := by
    have := congrArg yonedaEquiv e₁
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact DFunLike.congr_fun this 1
  have h12 : yonedaEquiv φ 1 ≤ yonedaEquiv φ 2 := stdSimplex.monotone_apply _ (by decide)
  rw [a₁, a₂] at h12
  exact absurd h12 (by decide)

/-- The identity of `Δ[1]♯` is not a complicial isofibration, although it lifts against every map:
its domain is not complicial. -/
theorem not_complicialIsofibrations_id_maximal_stdSimplex_one :
    ¬ complicialIsofibrations (𝟙 (maximal (Δ[1] : SSet.{u}))) :=
  fun h ↦ not_isComplicial_maximal_stdSimplex_one h.1

open modelCategoryQuillen in
/-- Test (Exercise D.1.ii): the maximal marking `S♯` is a complicial set iff `S` is a Kan
complex. Horn extensions are horn fillers, and thinness extensions are vacuous in `S♯`. -/
theorem isComplicial_maximal_iff_kanComplex (S : SSet.{u}) :
    (maximal S).IsComplicial ↔ KanComplex S := by
  constructor
  · intro hX
    refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
    rw [fibrations_eq]
    intro _ _ _ hf
    simp only [J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    refine ⟨fun {t _} _ ↦ ?_⟩
    obtain ⟨g, hg⟩ := hX ((admissibleSimplex.{u} (n + 1) i).restrictι Λ[n + 1, i])
      (Or.inl (ofHoms.mk (f := fun p : (n : ℕ) × Fin (n + 2) ↦
        (admissibleSimplex.{u} (p.1 + 1) p.2).restrictι Λ[p.1 + 1, p.2]) ⟨n, i⟩))
      ⟨t, fun _ _ _ ↦ trivial⟩
    exact ⟨⟨{ l := g.hom, fac_left := congrArg Hom.hom hg, fac_right := by subsingleton }⟩⟩
  · intro hX A B j hj f
    rcases hj with ⟨⟨n, k⟩⟩ | ⟨⟨n, k⟩⟩
    · obtain ⟨σ, hσ⟩ := @KanComplex.hornFilling S hX _ _ f.hom
      exact ⟨⟨σ, fun _ _ _ ↦ trivial⟩, Hom.ext hσ.symm⟩
    · exact ⟨⟨f.hom, fun _ _ _ ↦ trivial⟩, Hom.ext (Category.id_comp f.hom)⟩

/-- Witness: the maximally marked standard 1-simplex `Δ[1]♯`, in which every positive-dimensional
simplex, in particular the nondegenerate edge `0 → 1`, is thin.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1 and Notation 1.3.2;
Lurie, Higher Algebra; Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-def-marked-simplicial-set-2. -/
def stdSimplexOneSharp_prepWitness : Stratified.{0} :=
  maximal Δ[1]

/-- The nondegenerate edge `0 → 1` of `Δ[1]` is thin in `stdSimplexOneSharp_prepWitness`: the
marking is not the minimal one.
Catalogue: ht-def-marked-simplicial-set-2. -/
theorem stdSimplexOneSharp_prepWitness_edge_thin :
    stdSimplex.edge 1 0 1 (by decide) ∈ stdSimplexOneSharp_prepWitness.thin 0 :=
  trivial

/-- Witness: the identity of `Δ[1]` as a marked map `Δ[1]♭ ⟶ Δ[1]♯` from the minimal to the
maximal marking (not an isomorphism of marked simplicial sets).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1 and Notation 1.3.2;
Lurie, Higher Algebra; Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-def-marked-simplicial-set-2. -/
def flatToSharpStdSimplexOne_prepWitness :
    Hom (minimal (Δ[1] : SSet.{0})) (maximal Δ[1]) where
  hom := 𝟙 (Δ[1] : SSet.{0})
  map_thin _ _ _ := trivial

/-- A marking of `X` is exactly a family of sets of positive-dimensional simplices containing
every degenerate simplex of every positive dimension, degenerate edges included; the constructor
keeps the family. Catches a standing assumption that omits degenerate edges.
Catalogue: ht-def-marked-simplicial-set-2. -/
theorem mk_thin (X : SSet.{u}) (T : ∀ n : ℕ, Set (X _⦋n + 1⦌))
    (h : ∀ n, X.degenerate (n + 1) ⊆ T n) :
    (Stratified.mk X T h).toSSet = X ∧ (Stratified.mk X T h).thin = T :=
  ⟨rfl, rfl⟩

/-- Agreement (notation): a `∼`-decorated edge is a member of `thin 0`, and Mathlib's face
indexing `δ i` (face opposite vertex `i`) matches the source's orientation: in `Δ[1]♯` the edge
`0 → 1` is thin (not thin in `Δ[1]♭`), its 1st face `δ 1` is the vertex `0` and its 0th face
`δ 0` is the vertex `1`, so it is drawn as an arrow `0 → 1`.
Catalogue: ht-not-diagrammatic-and-orientation-conventions-for-marked-simplici. -/
theorem thin_orientation_agreement :
    stdSimplex.edge 1 0 1 (by decide) ∈ (maximal (Δ[1] : SSet.{u})).thin 0 ∧
      stdSimplex.edge 1 0 1 (by decide) ∉ (minimal (Δ[1] : SSet.{u})).thin 0 ∧
      (Δ[1] : SSet.{u}).δ 1 (stdSimplex.edge 1 0 1 (by decide)) = stdSimplex.obj₀Equiv.symm 0 ∧
      (Δ[1] : SSet.{u}).δ 0 (stdSimplex.edge 1 0 1 (by decide)) = stdSimplex.obj₀Equiv.symm 1 := by
  refine ⟨trivial, fun h ↦ ?_, stdSimplex.ext _ _ fun j ↦ ?_, stdSimplex.ext _ _ fun j ↦ ?_⟩
  · change stdSimplex.edge 1 0 1 (by decide) ∈ (Δ[1] : SSet.{u}).degenerate 1 at h
    rw [mem_degenerate_iff_notMem_nonDegenerate, stdSimplex.mem_nonDegenerate_iff_strictMono] at h
    exact h (by rw [Fin.strictMono_iff_lt_succ]; decide)
  · fin_cases j
    rfl
  · fin_cases j
    rfl

end SSet.Stratified


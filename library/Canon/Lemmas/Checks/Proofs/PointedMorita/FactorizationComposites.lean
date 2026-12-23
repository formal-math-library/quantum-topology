import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Composite
import Canon.Lemmas.Checks.PointedMorita.ChainFaces
import Canon.Lemmas.Checks.PointedMorita.Proofs.LineComposites
import Canon.Lemmas.Checks.PointedMorita.Proofs.OpenRestriction
import Canon.Lemmas.Checks.Proofs.PointedMorita.FactorizationCells
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagRows

/-!
# Composition of factorization algebras in the pointed Morita category

A factorization algebra on the line that is constructible for one marked point is a 1-morphism of
the pointed Morita category.  A factorization algebra that is constructible for the marked points
`0` and `1` gives two composable 1-morphisms, its restrictions to neighbourhoods of `0` and of `1`.
Their composite is its push-forward along the map that collapses the interval from `0` to `1`.

## Main definitions and results

* `HigherCat.PointedPresentation.IsComposition`: a pair of composable 1-morphisms, with their
  composite, is given by a factorization algebra with two marked points.
* `HigherCat.PointedPresentation.exists_isComposition`
* `HigherCat.IsPointedMoritaGamma.exists_isComposition`
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits TopologicalSpace Topology
open InfinityCat HigherCat FactorizationHomology ComparisonTheorems.TCPresentation

namespace Checks.PointedMorita

universe u

/-- Every composite algebra is the value at the identity of a composite algebra in the first power
of `q`. -/
theorem exists_isComposite_evalOne {n : ℕ} {V C : SSet.{u}} {q : V ⟶ NFin.{u}}
    {p : C ⟶ NDelta.{u} n} {t : C ⟶ V} (hq : IsCoCartesianFibration q) (ht : IsCutPullback q p t)
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C} (hM : DeltaAlg.IsComposite p I M) :
    ∃ X : NDelta.over.{u} I ⟶ (deltaPower q n (1 : ℕ) : SSet.{u}),
      DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I X ∧ X ≫ evalOne q n = M ≫ t := by
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq ht
  obtain ⟨X, -, rfl⟩ := exists_lift_of_rlp_mono hr
    (⊥ : (NDelta.over.{u} I).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    M (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨X, ?_, ?_⟩
  · rw [← he]
    exact (DeltaAlg.isComposite_comp_iff_of_rlp hr p I X).2 hM
  · rw [Category.assoc, het]
    rfl

end Checks.PointedMorita

namespace FactorizationHomology

/-- The open subsets of the Euclidean space with one coordinate as open subsets of the line. -/
abbrev lineOpens : nerve (OpenFam (ULift.{0} (Fin 1 → ℝ))) ⟶ nerve (OpenFam ℝ) :=
  nerveMap (OpenFam.preimage lineMap)

namespace LineRow

theorem isOpenEmbedding_shrink : IsOpenEmbedding shrink :=
  .of_continuous_injective_isOpenMap continuous_shrink strictMono_shrink.injective
    (isOpenMap_of_strictMono strictMono_shrink continuous_shrink)

theorem isOpenEmbedding_one_add_shrink : IsOpenEmbedding fun t => 1 + shrink t :=
  (Homeomorph.addLeft 1).isOpenEmbedding.comp isOpenEmbedding_shrink

end LineRow

end FactorizationHomology

namespace HigherCat

open Checks.PointedMorita LineRow

private theorem chainIndex_one (k : ℕ) : chainIndex k 1 = fun _ => ⦋k⦌ := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  first
    | exact rfl
    | simp [chainIndex]

private theorem flagIndex_one_one : flagIndex 1 1 = fun _ => ⦋1⦌ := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  first
    | exact rfl
    | simp [flagIndex]

/-- A morphism of families with one member is determined by its member. -/
private theorem eqToHom_comp_const {I J : Fin 1 → SimplexCategory} {a b : SimplexCategory}
    (hI : I = fun _ => a) (hJ : J = fun _ => b) (f : I ⟶ J) (φ : a ⟶ b) (h : HEq (f 0) φ) :
    eqToHom hI ≫ (fun _ => φ : (fun _ => a : Fin 1 → SimplexCategory) ⟶ fun _ => b) =
      f ≫ eqToHom hJ := by
  subst hI
  subst hJ
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact (eq_of_heq h).symm

private theorem eqToHom_edgeIndex_one (φ : ⦋1⦌ ⟶ ⦋2⦌) :
    eqToHom flagIndex_one_one ≫
        (fun _ => φ : (fun _ => ⦋1⦌ : Fin 1 → SimplexCategory) ⟶ fun _ => ⦋2⦌) =
      edgeIndex φ 1 ≫ eqToHom (chainIndex_one 2) := by
  refine eqToHom_comp_const flagIndex_one_one (chainIndex_one 2) (edgeIndex φ 1) φ (heq_of_eq ?_)
  first
    | exact rfl
    | exact (Category.id_comp _).trans (Category.comp_id _)
    | simp [edgeIndex]

/-- The edge of a chain of two 1-morphisms of `B⟨1⟩` along a monotone map from `[1]` to `[2]`. -/
abbrev chainEdge {a : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} a} (φ : ⦋1⦌ ⟶ ⦋2⦌)
    (σ : ((B.obj (1 : ℕ)).obj (op (chainIndex 2 a))) _⦋0⦌) :
    ((B.obj (1 : ℕ)).obj (op (flagIndex a 1))) _⦋0⦌ :=
  ((B.obj (1 : ℕ)).map (edgeIndex φ _).op).app (op ⦋0⦌) σ

variable {m : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1 + m)}

/-- The pair `σ` of composable 1-morphisms of the pointed Morita category `B` of `S`, with their
composite, *is the factorization algebra* `F` on the line with the marked points `0` and `1` if its
first 1-morphism is the restriction of `F` to a neighbourhood of `0`, its second 1-morphism is the
restriction of `F` to a neighbourhood of `1`, and their composite is the push-forward of `F` along
the map that collapses the interval from `0` to `1`. -/
def PointedPresentation.IsComposition (P : PointedPresentation S 1 B)
    (F : nerve (OpenFam ℝ) ⟶ P.values.total)
    (σ : ((B.obj (1 : ℕ)).obj (op (chainIndex 2 (1 + 1 + m)))) _⦋0⦌) : Prop :=
  P.IsCell 1 (lineOpens ≫ nerveMap (OpenFam.image isOpenEmbedding_shrink) ≫ F)
      (chainEdge (SimplexCategory.δ 2) σ) ∧
    P.IsCell 1 (lineOpens ≫ nerveMap (OpenFam.image isOpenEmbedding_one_add_shrink) ≫ F)
      (chainEdge (SimplexCategory.δ 0) σ) ∧
    P.IsCell 1 (lineOpens ≫ nerveMap (OpenFam.preimage collapse) ≫ F)
      (chainEdge (SimplexCategory.δ 1) σ)

/-- Composition with a monotone map, on the cells of rows of intervals. -/
noncomputable abbrev _root_.FactorizationHomology.LineRow.mapCells {N N' : ℕ} (φ : ⦋N⦌ ⟶ ⦋N'⦌) :
    Over (DeltaN.of fun _ : Fin 1 => ⦋N⦌) ⥤ Over (DeltaN.of fun _ : Fin 1 => ⦋N'⦌) :=
  Over.map ((DeltaN.lift.{0} 1).map (X := fun _ => ⦋N⦌) (Y := fun _ => ⦋N'⦌) fun _ => φ)

/-- The map of rows of intervals given by a monotone map `φ` and a map `Q` of open subsets of the
line that takes parts to parts over `φ` and keeps their order. -/
noncomputable def _root_.FactorizationHomology.LineRow.mapRow {N N' : ℕ} (φ : ⦋N⦌ ⟶ ⦋N'⦌)
    (Q : Opens ℝ →o Opens ℝ) (hpart : ∀ {i j : Fin (N + 1)} {U : Opens ℝ}, IsPart i j U →
      IsPart (φ.toOrderHom i) (φ.toOrderHom j) (Q U))
    (hlt : ∀ {U V : Opens ℝ}, (∀ x ∈ U, ∀ y ∈ V, x < y) → ∀ x ∈ Q U, ∀ y ∈ Q V, x < y) :
    LineRow N ⥤ LineRow N' where
  obj r :=
    { cells := (LineRow.mapCells φ).obj r.cells
      part := fun c => Q (r.part c)
      isPart := fun c => by
        have h := hpart (r.isPart c)
        exact h
      lt := fun c c' hc => by
        have h := hlt (r.lt c c' hc)
        exact h }
  map {r s} f := ⟨(LineRow.mapCells φ).map (Subtype.val f), by
    first
    | (intro c c' h; exact Q.monotone (Subtype.property f c c' h))
    | (intro c c' h; exact Q.monotone (Subtype.property f h))
    | (intro c c'; exact Q.monotone (Subtype.property f c c'))
    | (intro c; exact Q.monotone (Subtype.property f c))⟩
  map_id r := Subtype.ext ((LineRow.mapCells φ).map_id r.cells)
  map_comp f g := Subtype.ext ((LineRow.mapCells φ).map_comp (Subtype.val g) (Subtype.val f))

/-- The parts of the line for one marked point. -/
private theorem isPart_one_cases {i j : Fin (1 + 1)} {U : Opens ℝ} (h : IsPart i j U) :
    ∃ a b : ℝ, a < b ∧ (U : Set ℝ) = Set.Ioo a b ∧
      ((i = 0 ∧ j = 0 ∧ b ≤ 0) ∨ (i = 0 ∧ j = 1 ∧ a < 0 ∧ 0 < b) ∨ (i = 1 ∧ j = 1 ∧ 0 ≤ a)) := by
  obtain ⟨a, b, hab, hU, h⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := h 0
  have hz : (((0 : Fin 1) : ℕ) : ℝ) = 0 := by simp
  have htwo : ∀ k : Fin (1 + 1), k = 0 ∨ k = 1 := by decide
  refine ⟨a, b, hab, hU, ?_⟩
  rcases htwo i with rfl | rfl <;> rcases htwo j with rfl | rfl
  · exact .inl ⟨rfl, rfl, (h₃ (by decide)).trans_eq hz⟩
  · exact .inr (.inl ⟨rfl, rfl, (h₂ (by decide) (by decide)).1.trans_eq hz,
      hz.symm.trans_lt (h₂ (by decide) (by decide)).2⟩)
  · exact absurd hab (not_lt.2 ((h₃ (by decide)).trans (h₁ (by decide))))
  · exact .inr (.inr ⟨rfl, rfl, hz.symm.trans_le (h₁ (by decide))⟩)

/-- An interval is a part of the line for two marked points if each of these is on the right side. -/
private theorem isPart_two {i j : Fin (2 + 1)} {a b : ℝ} {U : Opens ℝ} (hij : i ≤ j) (hab : a < b)
    (hU : (U : Set ℝ) = Set.Ioo a b)
    (h₀ : (0 < i ∧ 0 ≤ a) ∨ (i ≤ 0 ∧ 0 < j ∧ a < 0 ∧ 0 < b) ∨ (j ≤ 0 ∧ b ≤ 0))
    (h₁ : (1 < i ∧ 1 ≤ a) ∨ (i ≤ 1 ∧ 1 < j ∧ a < 1 ∧ 1 < b) ∨ (j ≤ 1 ∧ b ≤ 1)) :
    IsPart i j U := by
  have h (k : Fin 2) (x : ℝ) (hx : ((k : ℕ) : ℝ) = x)
      (H : (k.castSucc < i ∧ x ≤ a) ∨ (i ≤ k.castSucc ∧ k.castSucc < j ∧ a < x ∧ x < b) ∨
        (j ≤ k.castSucc ∧ b ≤ x)) :
      (k.castSucc < i → ((k : ℕ) : ℝ) ≤ a) ∧
        (i ≤ k.castSucc → k.castSucc < j → a < ((k : ℕ) : ℝ) ∧ ((k : ℕ) : ℝ) < b) ∧
        (j ≤ k.castSucc → b ≤ ((k : ℕ) : ℝ)) := by
    subst hx
    rcases H with ⟨h, ha⟩ | ⟨h, h', hk⟩ | ⟨h, hb⟩
    · exact ⟨fun _ => ha, fun hi => absurd h (not_lt.2 hi),
        fun hj => absurd (h.trans_le hij) (not_lt.2 hj)⟩
    · exact ⟨fun hi => absurd h (not_le.2 hi), fun _ _ => hk, fun hj => absurd h' (not_lt.2 hj)⟩
    · exact ⟨fun hi => absurd (hij.trans h) (not_le.2 hi), fun _ hj => absurd h (not_le.2 hj),
        fun _ => hb⟩
  exact ⟨a, b, hab, hU, Fin.forall_fin_two.2 ⟨h 0 0 (by simp) h₀, h 1 1 (by simp) h₁⟩⟩

private theorem image_Ioo_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f)
    {a b : ℝ} (hab : a < b) : f '' Set.Ioo a b = Set.Ioo (f a) (f b) := by
  refine Set.Subset.antisymm ?_ (intermediate_value_Ioo hab.le hc.continuousOn)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hf hx.1, hf hx.2⟩

private theorem shrink_bounds (t : ℝ) : -1 < shrink t ∧ shrink t < 1 := by
  have h : 0 < 1 + |t| := by positivity
  constructor
  · change -1 < t / (1 + |t|)
    rw [lt_div_iff₀ h]
    linarith [neg_abs_le t]
  · change t / (1 + |t|) < 1
    rw [div_lt_one h]
    linarith [le_abs_self t]

private theorem shrink_at_zero : shrink 0 = 0 := zero_div _

/-- The neighbourhood of `0` takes parts for one marked point to parts for two marked points. -/
theorem _root_.FactorizationHomology.LineRow.isPart_image_shrink {i j : Fin (1 + 1)} {U : Opens ℝ}
    (h : IsPart i j U) :
    IsPart ((SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom i)
      ((SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom j)
      (⟨shrink '' (U : Set ℝ), isOpenEmbedding_shrink.isOpenMap _ U.isOpen⟩ : Opens ℝ) := by
  obtain ⟨a, b, hab, hU, h⟩ := isPart_one_cases h
  have hV : shrink '' (U : Set ℝ) = Set.Ioo (shrink a) (shrink b) := by
    rw [hU, image_Ioo_of_strictMono strictMono_shrink continuous_shrink hab]
  have hab' : shrink a < shrink b := strictMono_shrink hab
  have hb₁ : shrink b ≤ 1 := (shrink_bounds b).2.le
  rcases h with ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, ha⟩
  · have hb' : shrink b ≤ 0 := (strictMono_shrink.monotone hb).trans_eq shrink_at_zero
    exact isPart_two (i := 0) (j := 0) le_rfl hab' hV (.inr (.inr ⟨le_rfl, hb'⟩))
      (.inr (.inr ⟨by decide, hb₁⟩))
  · have ha' : shrink a < 0 := (strictMono_shrink ha).trans_eq shrink_at_zero
    have hb' : 0 < shrink b := shrink_at_zero.symm.trans_lt (strictMono_shrink hb)
    exact isPart_two (i := 0) (j := 1) (by decide) hab' hV
      (.inr (.inl ⟨le_rfl, by decide, ha', hb'⟩)) (.inr (.inr ⟨le_rfl, hb₁⟩))
  · have ha' : 0 ≤ shrink a := shrink_at_zero.symm.trans_le (strictMono_shrink.monotone ha)
    exact isPart_two (i := 1) (j := 1) le_rfl hab' hV (.inl ⟨by decide, ha'⟩)
      (.inr (.inr ⟨le_rfl, hb₁⟩))

/-- The neighbourhood of `1` takes parts for one marked point to parts for two marked points. -/
theorem _root_.FactorizationHomology.LineRow.isPart_image_one_add_shrink {i j : Fin (1 + 1)}
    {U : Opens ℝ} (h : IsPart i j U) :
    IsPart ((SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom i)
      ((SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom j)
      (⟨(fun t => 1 + shrink t) '' (U : Set ℝ),
        isOpenEmbedding_one_add_shrink.isOpenMap _ U.isOpen⟩ : Opens ℝ) := by
  obtain ⟨a, b, hab, hU, h⟩ := isPart_one_cases h
  have hf : StrictMono fun t => 1 + shrink t := fun x y hxy => by
    change 1 + shrink x < 1 + shrink y
    linarith [strictMono_shrink hxy]
  have hV : (fun t => 1 + shrink t) '' (U : Set ℝ) = Set.Ioo (1 + shrink a) (1 + shrink b) := by
    rw [hU]
    exact image_Ioo_of_strictMono hf (continuous_const.add continuous_shrink) hab
  have hab' : 1 + shrink a < 1 + shrink b := hf hab
  have ha₀ : 0 ≤ 1 + shrink a := by linarith [(shrink_bounds a).1]
  rcases h with ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, ha⟩
  · have hb' : shrink b ≤ 0 := (strictMono_shrink.monotone hb).trans_eq shrink_at_zero
    exact isPart_two (i := 1) (j := 1) le_rfl hab' hV (.inl ⟨by decide, ha₀⟩)
      (.inr (.inr ⟨le_rfl, by linarith⟩))
  · have ha' : shrink a < 0 := (strictMono_shrink ha).trans_eq shrink_at_zero
    have hb' : 0 < shrink b := shrink_at_zero.symm.trans_lt (strictMono_shrink hb)
    exact isPart_two (i := 1) (j := 2) (by decide) hab' hV (.inl ⟨by decide, ha₀⟩)
      (.inr (.inl ⟨le_rfl, by decide, by linarith, by linarith⟩))
  · have ha' : 0 ≤ shrink a := shrink_at_zero.symm.trans_le (strictMono_shrink.monotone ha)
    exact isPart_two (i := 2) (j := 2) le_rfl hab' hV (.inl ⟨by decide, ha₀⟩)
      (.inl ⟨by decide, by linarith⟩)

/-- Images under a strictly monotone map keep their order. -/
theorem _root_.FactorizationHomology.LineRow.lt_of_mem_image {f : ℝ → ℝ} (hf : StrictMono f)
    {U V : Opens ℝ} (h : ∀ x ∈ U, ∀ y ∈ V, x < y) :
    ∀ x ∈ f '' (U : Set ℝ), ∀ y ∈ f '' (V : Set ℝ), x < y := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hf (h x hx y hy)

private theorem collapse_cases (t : ℝ) : (t ≤ 0 ∧ collapse t = t) ∨
    (0 ≤ t ∧ t ≤ 1 ∧ collapse t = 0) ∨ (1 ≤ t ∧ collapse t = t - 1) := by
  have h : collapse t = min t 0 + max (t - 1) 0 := rfl
  rcases le_total t 0 with h₀ | h₀
  · have h₂ : t - 1 ≤ 0 := by linarith
    exact .inl ⟨h₀, by rw [h, min_eq_left h₀, max_eq_right h₂, add_zero]⟩
  · rcases le_total t 1 with h₁ | h₁
    · have h₂ : t - 1 ≤ 0 := by linarith
      exact .inr (.inl ⟨h₀, h₁, by rw [h, min_eq_right h₀, max_eq_right h₂, add_zero]⟩)
    · have h₂ : 0 ≤ t - 1 := by linarith
      exact .inr (.inr ⟨h₁, by rw [h, min_eq_right h₀, max_eq_left h₂, zero_add]⟩)

private theorem coe_comap_collapse {U : Opens ℝ} {a b a' b' : ℝ} (hU : (U : Set ℝ) = Set.Ioo a b)
    (h : ∀ t, (a < collapse t ∧ collapse t < b) ↔ (a' < t ∧ t < b')) :
    ((Opens.comap collapse U : Opens ℝ) : Set ℝ) = Set.Ioo a' b' :=
  Set.ext fun t => (Set.ext_iff.1 hU (collapse t)).trans (h t)

/-- The preimages under the collapse of the parts for one marked point are parts for two marked
points. -/
theorem _root_.FactorizationHomology.LineRow.isPart_comap_collapse {i j : Fin (1 + 1)}
    {U : Opens ℝ} (h : IsPart i j U) :
    IsPart ((SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom i)
      ((SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom j) (Opens.comap collapse U) := by
  obtain ⟨a, b, hab, hU, h⟩ := isPart_one_cases h
  have hab' : a + 1 < b + 1 := by linarith
  rcases h with ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, ha⟩
  · have hV := coe_comap_collapse (a' := a) (b' := b) hU fun t => by
      rcases collapse_cases t with ⟨h₁, h₂⟩ | ⟨h₁, h₁', h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂] <;>
        constructor <;> rintro ⟨h₃, h₄⟩ <;> constructor <;> linarith
    exact isPart_two (i := 0) (j := 0) le_rfl hab hV (.inr (.inr ⟨le_rfl, hb⟩))
      (.inr (.inr ⟨by decide, by linarith⟩))
  · have hV := coe_comap_collapse (a' := a) (b' := b + 1) hU fun t => by
      rcases collapse_cases t with ⟨h₁, h₂⟩ | ⟨h₁, h₁', h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂] <;>
        constructor <;> rintro ⟨h₃, h₄⟩ <;> constructor <;> linarith
    have hab₂ : a < b + 1 := by linarith
    exact isPart_two (i := 0) (j := 2) (by decide) hab₂ hV
      (.inr (.inl ⟨le_rfl, by decide, ha, by linarith⟩))
      (.inr (.inl ⟨by decide, by decide, by linarith, by linarith⟩))
  · have hV := coe_comap_collapse (a' := a + 1) (b' := b + 1) hU fun t => by
      rcases collapse_cases t with ⟨h₁, h₂⟩ | ⟨h₁, h₁', h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂] <;>
        constructor <;> rintro ⟨h₃, h₄⟩ <;> constructor <;> linarith
    exact isPart_two (i := 2) (j := 2) le_rfl hab' hV (.inl ⟨by decide, by linarith⟩)
      (.inl ⟨by decide, by linarith⟩)

/-- Preimages under the collapse keep their order. -/
theorem _root_.FactorizationHomology.LineRow.lt_of_mem_comap_collapse {U V : Opens ℝ}
    (h : ∀ x ∈ U, ∀ y ∈ V, x < y) :
    ∀ x ∈ Opens.comap collapse U, ∀ y ∈ Opens.comap collapse V, x < y := by
  intro x hx y hy
  refine not_le.1 fun hyx => ?_
  have hle : collapse y ≤ collapse x :=
    add_le_add (min_le_min hyx le_rfl) (max_le_max (sub_le_sub_right hyx 1) le_rfl)
  exact absurd (h (collapse x) hx (collapse y) hy) (not_lt.2 hle)

/-- Let a chain `σ` of two 1-morphisms be given by an algebra that has the values of `F` on all rows
of intervals. If a map `Q` of open subsets of the line takes the parts for one marked point to parts
for two marked points, over `φ`, then the edge `φ` of `σ` is the factorization algebra with the
values of `F` at the images under `Q`. -/
theorem PointedPresentation.isCell_chainEdge (P : PointedPresentation S 1 B)
    {F : nerve (OpenFam ℝ) ⟶ P.pointedRows.obj (op (zeroIndex m))}
    (hF : IsOperadMap (OpenFam.proj ℝ) (P.pointedProj.app (op (zeroIndex m))) F)
    {σ : ((B.obj (1 : ℕ)).obj (op (chainIndex 2 (1 + 1 + m)))) _⦋0⦌}
    {M : NDelta.over.{0} DeltaN.two ⟶ P.pointedRows.obj (op (zeroIndex m))}
    (hσ : IsCellOf (K := chainIndex 2 (1 + 1 + m)) P.embedding P.completion
      ((NDelta.overFunctor 1).map (eqToHom (chainIndex_one 2)) ≫ M) σ)
    (hE : AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
      (nerveMap LineRow.toOver ≫ M) (nerveMap LineRow.toFam ≫ F)) (φ : ⦋1⦌ ⟶ ⦋2⦌)
    (Q : Opens ℝ →o Opens ℝ) (hpart : ∀ {i j : Fin (1 + 1)} {U : Opens ℝ}, IsPart i j U →
      IsPart (φ.toOrderHom i) (φ.toOrderHom j) (Q U))
    (hlt : ∀ {U V : Opens ℝ}, (∀ x ∈ U, ∀ y ∈ V, x < y) → ∀ x ∈ Q U, ∀ y ∈ Q V, x < y)
    (hQ : ∀ U V : Opens ℝ, Disjoint (U : Set ℝ) V → Disjoint (Q U : Set ℝ) (Q V)) :
    P.IsCell 1 (lineOpens ≫ nerveMap (OpenFam.mapOpens Q hQ) ≫
      F ≫ P.forget.app (op (zeroIndex m))) (chainEdge φ σ) := by
  refine ⟨nerveMap (ofGlobular flagIndex_one_of_pos) ≫
      (NDelta.overFunctor 1).map (eqToHom flagIndex_one_one ≫ fun _ => φ) ≫ M,
    lineOpens ≫ nerveMap (OpenFam.mapOpens Q hQ) ≫ F, ?_,
    OpenFam.isOperadMap_mapOpens _ _ (OpenFam.isOperadMap_mapOpens _ _ hF), rfl, ?_⟩
  · have e : (NDelta.overFunctor 1).map (edgeIndex φ 1) ≫
        (NDelta.overFunctor 1).map (eqToHom (chainIndex_one 2)) ≫ M =
          (NDelta.overFunctor 1).map (eqToHom flagIndex_one_one ≫ fun _ => φ) ≫ M :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M)
        (((NDelta.overFunctor 1).map_comp _ _).symm.trans
          (congrArg (NDelta.overFunctor 1).map (eqToHom_edgeIndex_one φ).symm)))
    exact (congrArg (fun M => IsCellOf (K := flagIndex (1 + 1 + m) 1) P.embedding P.completion M
      (chainEdge φ σ)) e).mp (hσ.edge one_pos φ)
  · have e := CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (CubeFlagGrid.toRow ⋙ mapRow φ Q hpart hlt)) hE
    have e₁ : nerveMap (CubeFlagGrid.toRow ⋙ mapRow φ Q hpart hlt) ≫ nerveMap LineRow.toOver =
        nerveMap FlagGrid.toBase ≫ nerveMap (ofGlobular flagIndex_one_of_pos) ≫
          (NDelta.overFunctor 1).map (eqToHom flagIndex_one_one ≫ fun _ => φ) := by
      rw [CategoryTheory.Functor.map_comp]
      exact congrArg (· ≫ (NDelta.overFunctor.{0} 1).map fun _ => φ)
        CubeFlagGrid.nerveMap_toRow_toOver
    have e₂ : nerveMap (CubeFlagGrid.toRow ⋙ mapRow φ Q hpart hlt) ≫ nerveMap LineRow.toFam =
        nerveMap FlagGrid.toFam ≫ lineOpens ≫ nerveMap (OpenFam.mapOpens Q hQ) :=
      congrArg (· ≫ nerveMap (OpenFam.mapOpens Q hQ)) CubeFlagGrid.nerveMap_toRow_toFam
    rw [← Category.assoc, e₁, ← Category.assoc (nerveMap _) _ F, e₂] at e
    exact e

/-- Every factorization algebra on the line that is constructible for the marked points `0` and `1`
is a pair of composable 1-morphisms of the pointed Morita category, with their composite. -/
theorem PointedPresentation.exists_isComposition (P : PointedPresentation S 1 B)
    {F : nerve (OpenFam ℝ) ⟶ P.values.total}
    (hF : IsConstructibleFactorizationAlgebra 2 pairStrata P.values F) :
    ∃ σ, P.IsComposition F σ := by
  have h := P.isPointedMoritaRows
  have ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) _ _ :=
    IsPullback.of_hasPullback (C := SSet.{0}) (Z := NFin.{0}) _ (NDelta.cut 1)
  obtain ⟨M, F', hM, hF', rfl, hE⟩ :=
    LineRow.exists_isComposite hF (h.1 _) ht (h.2.1 _ _ ⟨_, ht⟩)
  obtain ⟨X, hX, hXM⟩ := exists_isComposite_evalOne (h.1 _).1.isCoCartesianFibration ht hM
  obtain ⟨σ, hσ⟩ := exists_isCellOf_chain P.isAlgRowsEmbedding P.completion one_pos
    (chainIndex_one 2) hX
  replace hσ := (congrArg (fun M => IsCellOf (K := chainIndex 2 (1 + 1 + m)) P.embedding P.completion
    ((NDelta.overFunctor 1).map (eqToHom (chainIndex_one 2)) ≫ M) σ) hXM).mp hσ
  have h₀ := isOpenEmbedding_shrink
  have h₁ := isOpenEmbedding_one_add_shrink
  exact ⟨σ, P.isCell_chainEdge hF' hσ hE (SimplexCategory.δ 2) (imageOpens h₀.isOpenMap)
      isPart_image_shrink (lt_of_mem_image strictMono_shrink) _,
    P.isCell_chainEdge hF' hσ hE (SimplexCategory.δ 0) (imageOpens h₁.isOpenMap)
      isPart_image_one_add_shrink (lt_of_mem_image (strictMono_shrink.const_add 1)) _,
    P.isCell_chainEdge hF' hσ hE (SimplexCategory.δ 1) (Opens.comap collapse)
      isPart_comap_collapse lt_of_mem_comap_collapse _⟩

/-- **The factorization algebras on the line that are constructible for two marked points are pairs
of composable 1-morphisms of the pointed Morita category of `S`, with their composites.** -/
theorem IsPointedMoritaGamma.exists_isComposition (h : IsPointedMoritaGamma S 1 B) {F}
    (hF : IsConstructibleFactorizationAlgebra 2 pairStrata h.presentation.values F) :
    ∃ σ, h.presentation.IsComposition F σ :=
  h.presentation.exists_isComposition hF

end HigherCat

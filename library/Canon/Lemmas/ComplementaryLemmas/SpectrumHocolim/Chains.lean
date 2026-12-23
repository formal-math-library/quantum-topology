import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.Topology.LocallyFinite

/-!
# Points of a homotopy colimit given by weights on a finite partial order

Let `P` be a finite partial order with a least element and `F : P ⥤ J`. Weights on `P` with sum
one, supported on a chain, and a point of `D (F ⊥)` give a point of the homotopy colimit, which
depends continuously on both.
-/

open CategoryTheory

universe u

namespace ComplementaryLemmas

namespace spectrumHocolim

section Weights

variable {P Q : Type} [Fintype P] [Fintype Q]

/-- The restriction of weights along an injective map whose image contains the support. -/
def restrictWeights (σ : Q → P) (hσ : σ.Injective) (w : stdSimplex ℝ P)
    (hw : ∀ p ∉ Set.range σ, w p = 0) : stdSimplex ℝ Q :=
  ⟨fun i => w (σ i), fun i => w.2.1 (σ i),
    (Fintype.sum_of_injective σ hσ _ _ hw fun _ => rfl).trans w.2.2⟩

open Classical in
theorem map_apply (f : Q → P) (s : stdSimplex ℝ Q) (p : P) :
    stdSimplex.map f s p = ∑ i, if f i = p then s i else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

theorem map_apply_injective {f : Q → P} (hf : f.Injective) (s : stdSimplex ℝ Q) (i : Q) :
    stdSimplex.map f s (f i) = s i := by
  classical
  simp only [map_apply, hf.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem map_apply_eq_zero (f : Q → P) (s : stdSimplex ℝ Q) {p : P} (hp : p ∉ Set.range f) :
    stdSimplex.map f s p = 0 := by
  rw [map_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg fun h => hp ⟨i, h⟩

theorem map_apply_ne_zero (f : Q → P) (s : stdSimplex ℝ Q) {i : Q} (hi : s i ≠ 0) :
    stdSimplex.map f s (f i) ≠ 0 := by
  classical
  rw [map_apply]
  refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩).ne'
  · split_ifs <;> [exact s.2.1 j; exact le_rfl]
  · rw [if_pos rfl]
    exact lt_of_le_of_ne (s.2.1 i) hi.symm

theorem map_injective {f : Q → P} (hf : f.Injective) :
    Function.Injective (stdSimplex.map (S := ℝ) f) := fun s t h => by
  ext i
  rw [← map_apply_injective hf s, h, map_apply_injective hf t]

theorem map_restrictWeights (σ : Q → P) (hσ : σ.Injective) (w : stdSimplex ℝ P)
    (hw : ∀ p ∉ Set.range σ, w p = 0) : stdSimplex.map σ (restrictWeights σ hσ w hw) = w := by
  ext p
  by_cases hp : p ∈ Set.range σ
  · obtain ⟨i, rfl⟩ := hp
    exact map_apply_injective hσ _ i
  · rw [hw p hp, map_apply_eq_zero _ _ hp]

variable [PartialOrder P]

/-- Weights on a chain come from a strictly increasing sequence. -/
theorem exists_chain (w : stdSimplex ℝ P) (hw : IsChain (· ≤ ·) {p | w p ≠ 0}) :
    ∃ (r : ℕ) (σ : Fin (r + 1) →o P) (u : stdSimplex ℝ (Fin (r + 1))),
      StrictMono σ ∧ (∀ i, u i ≠ 0) ∧ stdSimplex.map σ u = w := by
  classical
  let S := {p // w p ≠ 0}
  let : LinearOrder S :=
    { (inferInstance : PartialOrder S) with
      le_total := fun a b => hw.total a.2 b.2
      toDecidableLE := Classical.decRel _ }
  have : Nonempty S := by
    by_contra! h
    have h₀ : ∑ p, w p = 0 := Finset.sum_eq_zero fun p _ => by_contra fun hp => h.false ⟨p, hp⟩
    exact one_ne_zero ((stdSimplex.sum_eq_one w).symm.trans h₀)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := S))
  let e : Fin (r + 1) ≃o S := monoEquivOfFin S hr
  have he : StrictMono fun i => (e i).1 := fun _ _ h => e.strictMono h
  have h₀ : ∀ p ∉ Set.range fun i => (e i).1, w p = 0 := fun p hp => by_contra fun h =>
    hp ⟨e.symm ⟨p, h⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact ⟨r, ⟨fun i => (e i).1, he.monotone⟩, restrictWeights _ he.injective w h₀, he,
    fun i => (e i).2, map_restrictWeights _ he.injective w h₀⟩

end Weights

section Points

variable {J : Type u} [SmallCategory J] {D : J ⥤ OrthogonalSpectrum.{u}} {n : ℕ}

theorem map_f_map_f {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (x : (D.obj i).X n) :
    (D.map g).f n ((D.map f).f n x) = (D.map (f ≫ g)).f n x :=
  (congrFun (congrFun (congrArg MatrixGroupSpectrum.Hom.f (D.map_comp f g)) n) x).symm

variable {P : Type} [PartialOrder P] [OrderBot P] (F : P ⥤ J)

/-- The point with coordinates `s` on the chain `F ∘ θ`. -/
def chainPoint {m : ℕ} (θ : Fin (m + 1) →o P) (s : stdSimplex ℝ (Fin (m + 1)))
    (x : (D.obj (F.obj ⊥)).X n) : (spectrumHocolim D).X n :=
  mk (D := D) (θ.monotone.functor ⋙ F) s ((D.map (F.map (homOfLE bot_le))).f n x)

theorem chainPoint_map {m l : ℕ} (θ : Fin (m + 1) →o P) (ρ : Fin (l + 1) →o Fin (m + 1))
    (s : stdSimplex ℝ (Fin (l + 1))) (x : (D.obj (F.obj ⊥)).X n) :
    chainPoint F θ (stdSimplex.map ρ s) x = chainPoint F (θ.comp ρ) s x := by
  refine (mk_simplex (D := D) ρ _ s _).trans ?_
  refine congrArg (mk (D := D) ((θ.comp ρ).monotone.functor ⋙ F) s) ?_
  refine (map_f_map_f (D := D) _ _ x).trans ?_
  exact congrArg (fun f => (D.map f).f n x) (F.map_comp _ _).symm

variable [Fintype P]

/-- The point depends only on the weights on `P`. -/
theorem chainPoint_eq {m r : ℕ} {θ : Fin (m + 1) →o P} {σ : Fin (r + 1) →o P}
    (hσ : StrictMono σ) {s : stdSimplex ℝ (Fin (m + 1))} {u : stdSimplex ℝ (Fin (r + 1))}
    (h : stdSimplex.map σ u = stdSimplex.map θ s) (x : (D.obj (F.obj ⊥)).X n) :
    chainPoint F θ s x = chainPoint F σ u x := by
  obtain ⟨a, ι, s', -, hs', rfl⟩ := exists_chain s fun i _ j _ _ => le_total i j
  have hρ (i : Fin (a + 1)) : ∃ j, σ j = θ (ι i) := by
    by_contra hj
    refine map_apply_ne_zero (θ.comp ι) s' (hs' i) ?_
    have := map_apply_eq_zero σ u hj
    rwa [h, stdSimplex.map_comp_apply] at this
  choose ρ hρ using hρ
  let ρ' : Fin (a + 1) →o Fin (r + 1) := ⟨ρ, fun i j hij => hσ.le_iff_le.1 (by
    rw [hρ, hρ]
    exact θ.monotone (ι.monotone hij))⟩
  have hθ : θ.comp ι = σ.comp ρ' := OrderHom.ext _ _ (funext fun i => (hρ i).symm)
  have hu : stdSimplex.map ρ' s' = u := map_injective hσ.injective (by
    rw [h, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    exact congrArg (stdSimplex.map · s') (congrArg DFunLike.coe hθ).symm)
  rw [chainPoint_map, hθ, ← chainPoint_map, hu]

/-- The point given by weights on a chain of `P`. -/
noncomputable def weightPoint (w : stdSimplex ℝ P) (hw : IsChain (· ≤ ·) {p | w p ≠ 0})
    (x : (D.obj (F.obj ⊥)).X n) : (spectrumHocolim D).X n :=
  chainPoint F (exists_chain w hw).choose_spec.choose
    (exists_chain w hw).choose_spec.choose_spec.choose x

theorem weightPoint_eq {w : stdSimplex ℝ P} {hw : IsChain (· ≤ ·) {p | w p ≠ 0}} {m : ℕ}
    {θ : Fin (m + 1) →o P} {s : stdSimplex ℝ (Fin (m + 1))} (h : stdSimplex.map θ s = w)
    (x : (D.obj (F.obj ⊥)).X n) : weightPoint F w hw x = chainPoint F θ s x :=
  have hc := (exists_chain w hw).choose_spec.choose_spec.choose_spec
  (chainPoint_eq F hc.1 (hc.2.2.trans h.symm) x).symm

/-- The point depends continuously on the weights and on the point of the spectrum. -/
theorem continuous_weightPoint {Y : Type*} [TopologicalSpace Y] {w : Y → stdSimplex ℝ P}
    (hw : ∀ y, IsChain (· ≤ ·) {p | w y p ≠ 0}) (hc : Continuous w)
    {x : Y → (D.obj (F.obj ⊥)).X n} (hx : Continuous x) :
    Continuous fun y => weightPoint F (w y) (hw y) (x y) := by
  have hfin (r : ℕ) : Finite (Fin (r + 1) →o P) :=
    Finite.of_injective (fun σ => ⇑σ) DFunLike.coe_injective
  let ι := Σ r : Fin (Fintype.card P), {σ : Fin (r.1 + 1) →o P // StrictMono σ}
  let C (i : ι) : Set Y := {y | ∀ p ∉ Set.range i.2.1, w y p = 0}
  refine (locallyFinite_of_finite C).continuous (Set.iUnion_eq_univ_iff.2 fun y => ?_)
    (fun i => ?_) fun i => ?_
  · obtain ⟨r, σ, u, hσ, -, hu⟩ := exists_chain (w y) (hw y)
    have hr : r < Fintype.card P := by
      have := Fintype.card_le_of_injective σ hσ.injective
      rwa [Fintype.card_fin] at this
    refine ⟨⟨⟨r, hr⟩, σ, hσ⟩, fun p hp => ?_⟩
    rw [← hu]
    exact map_apply_eq_zero σ u hp
  · have : C i = ⋂ p ∈ (Set.range i.2.1)ᶜ, {y | w y p = 0} :=
      Set.ext fun y => (Set.mem_iInter₂ (s := fun p _ => {y | w y p = 0})).symm
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq
      ((continuous_apply p).comp (continuous_subtype_val.comp hc)) continuous_const
  · rw [continuousOn_iff_continuous_domRestrict]
    have h (y : C i) : weightPoint F (w y) (hw y) (x y) = chainPoint F i.2.1
        (restrictWeights i.2.1 i.2.2.injective (w y) y.2) (x y) :=
      weightPoint_eq F (map_restrictWeights _ i.2.2.injective (w y) y.2) _
    refine (continuous_congr h).2 ?_
    refine (continuous_mk (D := D) (i.2.1.monotone.functor ⋙ F)).comp (Continuous.prodMk ?_ ?_)
    · exact Continuous.subtype_mk (continuous_pi fun j => (continuous_apply (i.2.1 j)).comp
        (continuous_subtype_val.comp (hc.comp continuous_subtype_val))) _
    · exact ((D.map _).continuous_f n).comp (hx.comp continuous_subtype_val)

end Points

end spectrumHocolim

end ComplementaryLemmas

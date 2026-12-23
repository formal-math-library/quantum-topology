import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedCounit
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedUnit

/-!
# Horns of mixed maps

Restriction of mixed maps to an inner horn is a trivial fibration. So is restriction to the horn at
the last vertex of the maps with universal value at the last edge, and to the horn at the first
vertex of those with invertible value at the first edge: both follow from the triangle by spines
and by adding facets.

## Main results

* `HigherFusion.plainRestricts_innerHorn`
* `HigherFusion.goodRestricts_counitHorn`
* `HigherFusion.goodRestricts_unitHorn`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.stdSimplex (face)
open SSet.Subcomplex (range homOfLE)

namespace HigherFusion

variable {n : ℕ}

theorem face_le {a b : Finset (Fin (n + 1))} (h : a ⊆ b) :
    (face a : (Δ[n] : SSet.{0}).Subcomplex) ≤ face b :=
  (SSet.stdSimplex.face_le_face_iff _ _).2 h

theorem face_inf_le {a b c : Finset (Fin (n + 1))} (h : a ∩ b ⊆ c) :
    face a ⊓ face b ≤ (face c : (Δ[n] : SSet.{0}).Subcomplex) := by
  rw [SSet.stdSimplex.face_inter_face]
  exact face_le h

/-- Restriction along the two parts of a face at one of its vertices is a trivial fibration. -/
theorem restrictionEquivalences_split {X : SimplicialSpace.{0}} (hF : X.IsDiscretelyFibrant)
    (hX : X.IsSegalSpace) {T a b : Finset (Fin (n + 1))} {p : Fin (n + 1)} (hp : p ∈ T)
    (ha : T.filter (· ≤ p) = a) (hb : T.filter (p ≤ ·) = b)
    (h : face a ⊔ face b ≤ (face T : (Δ[n] : SSet.{0}).Subcomplex)) :
    X.restrictionEquivalences (homOfLE h) := by
  subst ha hb
  obtain ⟨_, hh⟩ := innerAnodyne_facets (n := n) _ _ T ∅ le_rfl hp (Finset.empty_subset _) rfl
  have key : ∀ A (hA : A ≤ (face T : (Δ[n] : SSet.{0}).Subcomplex)),
      A = face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
        (∅ : Finset (Fin (n + 1))).sup (fun j ↦ face (T.erase j)) →
      X.restrictionEquivalences (homOfLE hA) := by
    rintro _ _ rfl
    exact restrictionEquivalences_of_innerAnodyne hF hX hh
  exact key _ h (by rw [Finset.sup_empty, sup_bot_eq])

variable {C₀ C₁ : SimplicialSpace.{0}} (F : C₀ ⟶ C₁) (hF₀ : C₀.IsDiscretelyFibrant)
  (h₀ : C₀.IsSegalSpace) (hF₁ : C₁.IsDiscretelyFibrant) (h₁ : C₁.IsSegalSpace)

include hF₀ h₀ hF₁ h₁

/-- A face restricts trivially to its two parts at a vertex, when it lies in the left part or its
left part lies below that vertex. -/
theorem plainRestricts_split {Λ T a b : Finset (Fin (n + 1))} {p : Fin (n + 1)} (hp : p ∈ T)
    (ha : T.filter (· ≤ p) = a) (hb : T.filter (p ≤ ·) = b)
    (hL : T ⊆ Λ ∨ ∀ i ∈ T, i ∈ Λ → i ≤ p) :
    PlainRestricts F (face Λ : (Δ[n] : SSet.{0}).Subcomplex) (face a ⊔ face b) (face T) := by
  have h : face a ⊔ face b ≤ (face T : (Δ[n] : SSet.{0}).Subcomplex) :=
    ha ▸ hb ▸ sup_le (face_le (T.filter_subset _)) (face_le (T.filter_subset _))
  rcases hL with hL | hL
  · exact .of_left h (face_le hL) (restrictionEquivalences_split hF₀ h₀ hp ha hb h)
  · refine .of_right h ((face_inf_le fun i hi ↦ ?_).trans le_sup_left)
      (restrictionEquivalences_split hF₁ h₁ hp ha hb h)
    rw [Finset.mem_inter] at hi
    exact ha ▸ Finset.mem_filter.2 ⟨hi.2, hL i hi.2 hi.1⟩

variable {F} {L : (Δ[n] : SSet.{0}).Subcomplex} {v w x : Fin (n + 1)}
  {S : Set (SSet.π₀ (mixedMaps F L (face {v, w})))} {s : Finset (Fin (n + 1))}

omit h₀ h₁ in
/-- Spines move the triangle through a chosen edge to every face containing that edge. -/
theorem goodRestricts_of_triangle (hx : x ∈ s) (hv : v ∉ s) (hw : w ∉ s)
    (hT : PlainRestricts F L (face (insert v s) ⊔ face {v, w}) (face (insert v (insert w s))))
    (hC : PlainRestricts F L (face s ⊔ face {x, v}) (face (insert v s)))
    (h3 : PlainRestricts F L (face {x, v} ⊔ face {v, w}) (face {x, v, w}))
    (hW : PlainRestricts F L (face s ⊔ face {x, w}) (face (insert w s)))
    (hgood : GoodRestricts F L S (face {x, w} ⊔ face {v, w}) (face {x, v, w})) :
    GoodRestricts F L S (face (insert w s) ⊔ face {v, w}) (face (insert v (insert w s))) := by
  have hs : ∀ {a : Finset (Fin (n + 1))}, (∀ i ∈ a, i = x ∨ i = v ∨ i = w) →
      s ∩ a ⊆ {x} := fun {a} ha i hi ↦ by
    rw [Finset.mem_inter] at hi
    rcases ha i hi.2 with rfl | rfl | rfl
    exacts [Finset.mem_singleton_self _, absurd hi.1 hv, absurd hi.1 hw]
  have hxvw : ∀ i ∈ ({x, v, w} : Finset (Fin (n + 1))), i = x ∨ i = v ∨ i = w := fun i hi ↦ by
    simpa using hi
  -- up to the union with the part opposite the kept end
  have e₁ : (face s ⊔ face {x, v} ⊔ face {v, w}) ⊓ face (insert v s) =
      (face s ⊔ face {x, v} : (Δ[n] : SSet.{0}).Subcomplex) := by
    refine le_antisymm ?_ (le_inf le_sup_left (sup_le (face_le (Finset.subset_insert _ _))
      (face_le (by simp [Finset.insert_subset_iff, hx]))))
    rw [subcomplex_sup_inf]
    refine sup_le inf_le_left (((face_inf_le (c := {x, v}) fun i hi ↦ ?_)).trans le_sup_right)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    grind
  have a₁ : GoodRestricts F L S (face s ⊔ face {x, v} ⊔ face {v, w})
      (face (insert v (insert w s))) := by
    refine GoodRestricts.trans ((e₁.symm ▸ hC).sup.good le_sup_right) ?_
    have e : face s ⊔ face {x, v} ⊔ face {v, w} ⊔ face (insert v s) =
        (face (insert v s) ⊔ face {v, w} : (Δ[n] : SSet.{0}).Subcomplex) :=
      le_antisymm (sup_le (sup_le (sup_le (le_sup_of_le_left (face_le (Finset.subset_insert _ _)))
        (le_sup_of_le_left (face_le (by simp [Finset.insert_subset_iff, hx])))) le_sup_right)
        le_sup_left) (sup_le le_sup_right (le_sup_of_le_left le_sup_right))
    rw [e]
    exact hT.good le_sup_right
  have e₂ : (face s ⊔ face {x, v} ⊔ face {v, w}) ⊓ face {x, v, w} =
      (face {x, v} ⊔ face {v, w} : (Δ[n] : SSet.{0}).Subcomplex) := by
    refine le_antisymm ?_ (le_inf (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
      (sup_le (face_le (by simp [Finset.insert_subset_iff]))
        (face_le (by simp))))
    rw [subcomplex_sup_inf, subcomplex_sup_inf]
    exact sup_le (sup_le (((face_inf_le (hs hxvw)).trans (face_le (by simp))).trans le_sup_left)
      (le_sup_of_le_left inf_le_left)) (le_sup_of_le_right inf_le_left)
  have a₃ : GoodRestricts F L S (face s ⊔ face {x, v, w} ⊔ face {v, w})
      (face (insert v (insert w s))) := by
    have h := (e₂.symm ▸ h3).sup.good (S := S) le_sup_right
    have e : face s ⊔ face {x, v} ⊔ face {v, w} ⊔ face {x, v, w} =
        (face s ⊔ face {x, v, w} ⊔ face {v, w} : (Δ[n] : SSet.{0}).Subcomplex) :=
      le_antisymm (sup_le (sup_le (sup_le (le_sup_of_le_left le_sup_left)
        (le_sup_of_le_left (le_sup_of_le_right (face_le (by simp [Finset.insert_subset_iff])))))
          le_sup_right) (le_sup_of_le_left le_sup_right))
        (sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left)) le_sup_right)
          (le_sup_of_le_left le_sup_right))
    refine GoodRestricts.cancel hF₀ hF₁ ?_ (e ▸ h) a₁
    exact sup_le (sup_le (face_le ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
      (face_le (by simp [Finset.insert_subset_iff, hx])))
      (face_le (by simp [Finset.insert_subset_iff]))
  have e₃ : (face s ⊔ face {x, w} ⊔ face {v, w}) ⊓ face {x, v, w} =
      (face {x, w} ⊔ face {v, w} : (Δ[n] : SSet.{0}).Subcomplex) := by
    refine le_antisymm ?_ (le_inf (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
      (sup_le (face_le (by simp [Finset.insert_subset_iff]))
        (face_le (by simp))))
    rw [subcomplex_sup_inf, subcomplex_sup_inf]
    exact sup_le (sup_le (((face_inf_le (hs hxvw)).trans (face_le (by simp))).trans le_sup_left)
      (le_sup_of_le_left inf_le_left)) (le_sup_of_le_right inf_le_left)
  have t₂ : GoodRestricts F L S (face s ⊔ face {x, w} ⊔ face {v, w})
      (face (insert v (insert w s))) := by
    refine GoodRestricts.trans (GoodRestricts.sup (e₃.symm ▸ hgood)) ?_
    have e : face s ⊔ face {x, w} ⊔ face {v, w} ⊔ face {x, v, w} =
        (face s ⊔ face {x, v, w} ⊔ face {v, w} : (Δ[n] : SSet.{0}).Subcomplex) :=
      le_antisymm (sup_le (sup_le (sup_le (le_sup_of_le_left le_sup_left)
        (le_sup_of_le_left (le_sup_of_le_right (face_le (by simp [Finset.insert_subset_iff])))))
          le_sup_right) (le_sup_of_le_left le_sup_right))
        (sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left)) le_sup_right)
          (le_sup_of_le_left le_sup_right))
    exact e ▸ a₃
  have e₄ : (face s ⊔ face {x, w} ⊔ face {v, w}) ⊓ face (insert w s) =
      (face s ⊔ face {x, w} : (Δ[n] : SSet.{0}).Subcomplex) := by
    refine le_antisymm ?_ (le_inf le_sup_left (sup_le (face_le (Finset.subset_insert _ _))
      (face_le (by simp [Finset.insert_subset_iff, hx]))))
    rw [subcomplex_sup_inf]
    refine sup_le inf_le_left ((face_inf_le (c := {x, w}) fun i hi ↦ ?_).trans le_sup_right)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    grind
  have h := (e₄.symm ▸ hW).sup.good (S := S) le_sup_right
  have e : face s ⊔ face {x, w} ⊔ face {v, w} ⊔ face (insert w s) =
      (face (insert w s) ⊔ face {v, w} : (Δ[n] : SSet.{0}).Subcomplex) :=
    le_antisymm (sup_le (sup_le (sup_le (le_sup_of_le_left (face_le (Finset.subset_insert _ _)))
      (le_sup_of_le_left (face_le (by simp [Finset.insert_subset_iff, hx])))) le_sup_right)
      le_sup_left) (sup_le le_sup_right (le_sup_of_le_left le_sup_right))
  exact GoodRestricts.cancel hF₀ hF₁ (sup_le (face_le (Finset.subset_insert _ _))
    (face_le (by simp [Finset.insert_subset_iff]))) (e ▸ h) t₂

omit h₀ h₁ in
/-- Adding facets opposite other vertices. -/
theorem goodRestricts_facets {U : Finset (Fin (n + 1))} (hv : v ∉ U) (hw : w ∉ U)
    (base : ∀ s ⊆ U,
      GoodRestricts F L S (face (insert w s) ⊔ face {v, w}) (face (insert v (insert w s))))
    (R s : Finset (Fin (n + 1))) (hR : R ⊆ s) (hs : s ⊆ U) :
    GoodRestricts F L S (face (insert w s) ⊔ face {v, w} ⊔
      R.sup (fun i ↦ face (insert v (insert w (s.erase i))))) (face (insert v (insert w s))) := by
  induction R using Finset.induction_on generalizing s with
  | empty => simpa using base s hs
  | insert d R hd ih =>
    obtain ⟨hds, hR⟩ := Finset.insert_subset_iff.1 hR
    have hR' : R ⊆ s.erase d := fun i hi ↦ Finset.mem_erase.2 ⟨fun e ↦ hd (e ▸ hi), hR hi⟩
    have h' := ih s hR hs
    have h'' := ih (s.erase d) hR' ((Finset.erase_subset _ _).trans hs)
    have hdv : d ≠ v := fun e ↦ hv (e ▸ hs hds)
    have hdw : d ≠ w := fun e ↦ hw (e ▸ hs hds)
    have e : (face (insert w (s.erase d)) ⊔ face {v, w} ⊔
        R.sup (fun i ↦ face (insert v (insert w ((s.erase d).erase i)))) :
          (Δ[n] : SSet.{0}).Subcomplex) =
        (face (insert w s) ⊔ face {v, w} ⊔
          R.sup (fun i ↦ face (insert v (insert w (s.erase i))))) ⊓
            face (insert v (insert w (s.erase d))) := by
      rw [subcomplex_sup_inf, subcomplex_sup_inf,
        Finset.apply_sup_eq_sup_comp (· ⊓ face (insert v (insert w (s.erase d))))
          (fun _ _ ↦ subcomplex_sup_inf _ _ _) (bot_inf_eq _)]
      simp only [Function.comp_def, SSet.stdSimplex.face_inter_face]
      refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (congrArg face (Finset.ext fun i ↦ ?_))
        (congrArg face (Finset.ext fun i ↦ ?_))) (Finset.sup_congr rfl fun j hj ↦
          congrArg face (Finset.ext fun i ↦ ?_))
      · simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        grind
      · simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase]
        grind
      · simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        grind
    rw [e] at h''
    have e' : face (insert w s) ⊔ face {v, w} ⊔
        R.sup (fun i ↦ face (insert v (insert w (s.erase i)))) ⊔
          face (insert v (insert w (s.erase d))) =
        (face (insert w s) ⊔ face {v, w} ⊔ (insert d R).sup
          (fun i ↦ face (insert v (insert w (s.erase i)))) : (Δ[n] : SSet.{0}).Subcomplex) := by
      rw [Finset.sup_insert, sup_assoc, sup_comm (face (insert v (insert w (s.erase d))))]
    exact GoodRestricts.cancel hF₀ hF₁
      (sup_le (sup_le (face_le (Finset.subset_insert _ _))
        (face_le (by simp [Finset.insert_subset_iff])))
        (Finset.sup_le fun i _ ↦ face_le (Finset.insert_subset_insert _
          (Finset.insert_subset_insert _ (Finset.erase_subset _ _)))))
      (e' ▸ h''.sup) h'

omit h₀ h₁ in
/-- A horn restricts trivially on good maps when its faces through the chosen edge do. -/
theorem goodRestricts_horn {m : ℕ} {L : (Δ[m + 2] : SSet.{0}).Subcomplex} {v w : Fin (m + 3)}
    {S : Set (SSet.π₀ (mixedMaps F L (face {v, w})))} (hvw : v ≠ w)
    (base : ∀ s ⊆ ({v, w}ᶜ : Finset (Fin (m + 3))),
      GoodRestricts F L S (face (insert w s) ⊔ face {v, w}) (face (insert v (insert w s)))) :
    GoodRestricts F L S (Λ[m + 2, w] : (Δ[m + 2] : SSet.{0}).Subcomplex) ⊤ := by
  let U : Finset (Fin (m + 3)) := {v, w}ᶜ
  obtain ⟨u, hu⟩ : U.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair hvw, Fintype.card_fin]
    omega
  have h := goodRestricts_facets hF₀ hF₁ (by simp) (by simp) base U U le_rfl le_rfl
  have hU : insert v (insert w U) = Finset.univ := by
    ext i
    simp [U]
    grind
  have herase : ∀ i ∈ U, insert v (insert w (U.erase i)) = ({i}ᶜ : Finset (Fin (m + 3))) := by
    intro i hi
    ext j
    simp [U] at hi ⊢
    grind
  have hw' : insert w U = ({v}ᶜ : Finset (Fin (m + 3))) := by
    ext j
    simp [U]
    grind
  rw [hU, SSet.stdSimplex.face_univ] at h
  have e : (Λ[m + 2, w] : (Δ[m + 2] : SSet.{0}).Subcomplex) = face (insert w U) ⊔ face {v, w} ⊔
      U.sup (fun i ↦ face (insert v (insert w (U.erase i)))) := by
    rw [SSet.horn_eq_iSup]
    refine le_antisymm (iSup_le fun j ↦ ?_) (sup_le (sup_le ?_ ?_) (Finset.sup_le fun i hi ↦ ?_))
    · by_cases hj : j.1 = v
      · exact le_sup_of_le_left (le_sup_of_le_left (face_le (by rw [hw', hj])))
      · have hjU : j.1 ∈ U := by
          have hjw : j.1 ≠ w := fun e ↦ j.2 (Set.mem_singleton_iff.2 e)
          simp only [U, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hj, hjw⟩
        exact le_sup_of_le_right ((face_le (herase _ hjU).ge).trans
          (Finset.le_sup (f := fun i ↦ face (insert v (insert w (U.erase i)))) hjU))
    · exact le_iSup_of_le ⟨v, hvw⟩ (face_le hw'.le)
    · have hu' : u ≠ v ∧ u ≠ w := by simpa [U] using hu
      refine le_iSup_of_le ⟨u, fun e ↦ hu'.2 (Set.mem_singleton_iff.1 e)⟩ (face_le ?_)
      simpa [Finset.insert_subset_iff, eq_comm] using hu'
    · refine le_iSup_of_le ⟨i, fun e ↦ ?_⟩ (face_le (herase i hi).le)
      have := Set.mem_singleton_iff.1 e
      simp [U, this] at hi
  exact e ▸ h

variable (F)

omit hF₀ h₀ in
/-- Restriction of mixed maps to an inner horn is a trivial fibration, when the last vertex is
not in the left part. -/
theorem plainRestricts_innerHorn {Λ : Finset (Fin (n + 1))} {q : Fin (n + 1)} (h0 : 0 < q)
    (hn : q < Fin.last n) (hΛ : Fin.last n ∉ Λ) :
    PlainRestricts F (face Λ : (Δ[n] : SSet.{0}).Subcomplex) Λ[n, q] ⊤ := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by
    have := Fin.lt_def.1 h0
    have := Fin.lt_def.1 hn
    simp only [Fin.val_zero, Fin.val_last] at *
    omega⟩
  refine .of_right le_top (inf_le_left.trans ?_) ?_
  · rw [SSet.horn_eq_iSup]
    refine le_iSup_of_le ⟨Fin.last _, fun e ↦ hn.ne (Set.mem_singleton_iff.1 e).symm⟩ (face_le ?_)
    intro i hi
    rw [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hΛ hi
  · have e : SSet.Subcomplex.homOfLE
        (le_top : (Λ[n + 2, q] : (Δ[n + 2] : SSet.{0}).Subcomplex) ≤ ⊤) ≫
        (⊤ : (Δ[n + 2] : SSet.{0}).Subcomplex).ι = (Λ[n + 2, q] : Subfunctor _).ι :=
      SSet.Subcomplex.homOfLE_ι _
    refine (restrictionEquivalences_iff_of_arrowIso (Arrow.isoMk (f := Arrow.mk
      (SSet.Subcomplex.homOfLE
        (le_top : (Λ[n + 2, q] : (Δ[n + 2] : SSet.{0}).Subcomplex) ≤ ⊤)))
      (g := Arrow.mk (Λ[n + 2, q] : (Δ[n + 2] : SSet.{0}).Subcomplex).ι) (Iso.refl _)
      (asIso (⊤ : (Δ[n + 2] : SSet.{0}).Subcomplex).ι)
      ((Category.id_comp _).trans e.symm))).2 ?_
    exact restrictionEquivalences_of_innerAnodyne hF₁ h₁
      (SSet.innerAnodyneExtensions.horn_ι h0 hn)

omit hF₀ h₀ hF₁ h₁ in
/-- An equality of subcomplexes restricts trivially on mixed maps. -/
theorem plainRestricts_of_eq {K : SSet.{0}} (L : K.Subcomplex) {A B : K.Subcomplex} (e : A = B) :
    PlainRestricts F L A B := by
  subst e
  refine .of_parts le_rfl (restrictionEquivalences_of_eq C₀ _ rfl)
    (restrictionEquivalences_of_eq C₁ _ (sup_eq_left.2 inf_le_right))

omit hF₀ h₀ hF₁ h₁

/-- Restriction to the horn at the last vertex is trivial on mixed maps with universal value at
the last edge. -/
theorem goodRestricts_counitHorn {m : ℕ} (A : SegalAdjunction C₀ C₁)
    (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
    (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant) {Λ : Finset (Fin (m + 3))}
    (hΛ : Λ = {Fin.last (m + 2)}ᶜ) (h : (Fin.last (m + 1)).castSucc ∈ Λ) :
    GoodRestricts A.left (face Λ) (counitClasses A (Fin.castSucc_lt_last _) h)
      (Λ[m + 2, Fin.last (m + 2)] : (Δ[m + 2] : SSet.{0}).Subcomplex) ⊤ := by
  subst hΛ
  let v : Fin (m + 3) := (Fin.last (m + 1)).castSucc
  let w : Fin (m + 3) := Fin.last (m + 2)
  have hvw : v < w := Fin.castSucc_lt_last _
  have hle : ∀ i : Fin (m + 3), i ≠ w → i ≤ v := fun i hi ↦ by
    have h₁ : (i : ℕ) ≠ m + 2 := fun e ↦ hi (Fin.ext e)
    have h₂ := i.isLt
    exact Fin.le_def.2 (show (i : ℕ) ≤ m + 1 by omega)
  have hw : w ∉ ({w}ᶜ : Finset (Fin (m + 3))) := by simp
  have hp := fun {T a b : Finset (Fin (m + 3))} {p} ↦
    plainRestricts_split (n := m + 2) A.left hF₀ h₀.toIsSegalSpace hF₁ h₁.toIsSegalSpace
      (Λ := ({w}ᶜ : Finset (Fin (m + 3)))) (T := T) (a := a) (b := b) (p := p)
  refine goodRestricts_horn hF₀ hF₁ hvw.ne fun s hs ↦ ?_
  have hs' : ∀ i ∈ s, i < v ∧ i < w := fun i hi ↦ by
    have := hs hi
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact ⟨lt_of_le_of_ne (hle i this.2) this.1, lt_of_le_of_ne (Fin.le_last i) this.2⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact (plainRestricts_of_eq _ _ (le_antisymm (sup_le (face_le (Finset.subset_insert _ _))
      le_rfl) (le_sup_of_le_right le_rfl))).good le_sup_right
  let x := s.max' hne
  have hxs : x ∈ s := s.max'_mem hne
  have hx : ∀ i ∈ s, i ≤ x := fun i hi ↦ s.le_max' i hi
  obtain ⟨hxv, hxw⟩ := hs' x hxs
  refine goodRestricts_of_triangle hF₀ hF₁ hxs (fun hi ↦ (hs' _ hi).1.false)
    (fun hi ↦ (hs' _ hi).2.false) (hp (p := v) (by simp [v]) ?_ ?_ (Or.inr fun i _ hi ↦ ?_))
    (hp (p := x) (by simp [hxs]) ?_ ?_ (Or.inl fun i hi ↦ ?_))
    (hp (p := v) (by simp [v]) ?_ ?_ (Or.inr fun i _ hi ↦ ?_))
    (hp (p := x) (by simp [hxs]) ?_ ?_ (Or.inr fun i hiT hi ↦ ?_))
    (goodRestricts_counitTriangle A h₀ h₁ hF₀ hF₁ hxv hvw (by simpa using hxw.ne) h hw)
  all_goals try (ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton])
  all_goals try simp only [Finset.mem_compl, Finset.mem_singleton] at *
  all_goals first | exact hle _ ‹_› | grind

/-- Restriction to the horn at the first vertex is trivial on mixed maps with invertible value at
the first edge. -/
theorem goodRestricts_unitHorn {m : ℕ} (F : C₀ ⟶ C₁) (h₀ : C₀.IsSegalSpace)
    (h₁ : C₁.IsCompleteSegalSpace) (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)
    {Λ : Finset (Fin (m + 3))} (hΛ : Λ = {0}) :
    GoodRestricts F (face Λ) (unitClasses F Λ (Fin.succ_pos (0 : Fin (m + 2))))
      (Λ[m + 2, 0] : (Δ[m + 2] : SSet.{0}).Subcomplex) ⊤ := by
  subst hΛ
  let v : Fin (m + 3) := (0 : Fin (m + 2)).succ
  let w : Fin (m + 3) := 0
  have hwv : w < v := Fin.succ_pos _
  have hle : ∀ i : Fin (m + 3), i ≠ w → v ≤ i := fun i hi ↦ by
    have h₁ : (i : ℕ) ≠ 0 := fun e ↦ hi (Fin.ext e)
    exact Fin.le_def.2 (show 1 ≤ (i : ℕ) by omega)
  have hp := fun {T a b : Finset (Fin (m + 3))} {p} ↦
    plainRestricts_split (n := m + 2) F hF₀ h₀ hF₁ h₁.toIsSegalSpace
      (Λ := ({w} : Finset (Fin (m + 3)))) (T := T) (a := a) (b := b) (p := p)
  have hw : (face {w, v} : (Δ[m + 2] : SSet.{0}).Subcomplex) = face {v, w} := by
    rw [Finset.pair_comm]
  have key : ∀ G : (Δ[m + 2] : SSet.{0}).Subcomplex, face {w, v} = G →
      (∀ S : Set (SSet.π₀ (mixedMaps F (face {w}) G)),
        (∀ P Q, GoodRestricts F (face {w}) (unitClasses F {w} hwv) P Q →
          GoodRestricts F (face {w}) S P Q) →
        GoodRestricts F (face {w}) S (Λ[m + 2, w] : (Δ[m + 2] : SSet.{0}).Subcomplex) ⊤) →
      GoodRestricts F (face {w}) (unitClasses F {w} hwv) Λ[m + 2, w] ⊤ := by
    rintro _ rfl h
    exact h _ fun _ _ h ↦ h
  refine key _ hw fun S hS ↦ goodRestricts_horn hF₀ hF₁ hwv.ne' fun s hs ↦ ?_
  have tri : ∀ x, v < x → GoodRestricts F (face {w}) S
      (face {x, w} ⊔ face {v, w}) (face {x, v, w}) := by
    intro x hx
    refine hS _ _ ?_
    have h := goodRestricts_unitTriangle F hF₁ h₁ hF₀ hwv hx (Finset.mem_singleton_self w)
      (by simpa using hwv.ne') (by simpa using (hwv.trans hx).ne')
    rwa [show ({x, v, w} : Finset (Fin (m + 3))) = {w, v, x} by ext; simp; grind, sup_comm,
      Finset.pair_comm x w, Finset.pair_comm v w]
  have hs' : ∀ i ∈ s, v < i ∧ w < i := fun i hi ↦ by
    have := hs hi
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact ⟨lt_of_le_of_ne (hle i this.2) (Ne.symm this.1), Fin.pos_iff_ne_zero.2 this.2⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact (plainRestricts_of_eq _ _ (le_antisymm (sup_le (face_le (Finset.subset_insert _ _))
      le_rfl) (le_sup_of_le_right le_rfl))).good le_sup_right
  let x := s.min' hne
  have hxs : x ∈ s := s.min'_mem hne
  have hx : ∀ i ∈ s, x ≤ i := fun i hi ↦ s.min'_le i hi
  obtain ⟨hvx, hwx⟩ := hs' x hxs
  refine goodRestricts_of_triangle hF₀ hF₁ hxs (fun hi ↦ (hs' _ hi).1.false)
    (fun hi ↦ (hs' _ hi).2.false) ?_ ?_ ?_ ?_ (tri x hvx) <;> rw [sup_comm]
  on_goal 1 => refine hp (p := v) (by simp) ?_ ?_ (Or.inr fun i _ hi ↦ ?_)
  on_goal 4 => refine hp (p := x) (by simp [hxs]) ?_ ?_ (Or.inr fun i _ hi ↦ ?_)
  on_goal 7 => refine hp (p := v) (by simp) ?_ ?_ (Or.inr fun i _ hi ↦ ?_)
  on_goal 10 => refine hp (p := x) (by simp [hxs]) ?_ ?_ (Or.inr fun i _ hi ↦ ?_)
  all_goals clear hp tri hS hs
  all_goals try (ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton])
  all_goals try simp only [Finset.mem_singleton] at hi
  all_goals grind

end HigherFusion

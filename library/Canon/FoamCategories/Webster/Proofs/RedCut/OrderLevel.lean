/-
The corners of red orders modulo the cut ideal as levels of the tower of `T^λ`.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.AddLast
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Orders
import Canon.FoamCategories.Webster.Proofs.RedCut.Relabel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Levels

/-!
# The corner of an order of red colours is a level of `T^λ`

Over black colours and `L` red ones, let `f` list some of the red colours. Reading off the
weights with these colours and passing to the tower of `T^(λ ∘ f)` is one to one on the corner of
this order modulo the cut ideal and onto the level, and takes an added black strand to one.

## Main definitions

* `FloerLinks.Webster.RedCut.orderLevel`: the map to the level.

## Main statements

* `FloerLinks.Webster.RedCut.eq_zero_of_orderLevel`: it is one to one on the corner.
* `FloerLinks.Webster.RedCut.exists_orderLevel_eq`: it is onto the level.
-/

noncomputable section

universe u v

open Canon Canon.KLR Canon.KLR.SizeAlgebra
open Canon.Stendhal (finP finPoly orderedLists redContent extParams sizeCornerMap)
open scoped Classical

namespace FloerLinks.Webster.RedCut

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : KLRParameters D k) {L ℓ : ℕ} (lam : Fin L → I → ℕ) (f : Fin ℓ ↪ Fin L) (n : ℕ)

/-- The red colours. -/
abbrev redColours (I : Type u) (L : ℕ) : Set (I ⊕ Fin L) := Set.range Sum.inr

/-- The order of red colours that `f` lists. -/
def orderList : List (I ⊕ Fin L) := (List.finRange ℓ).map fun m => Sum.inr (f m)

/-- The colours of that order among all. -/
abbrev orderColours (I : Type u) {L ℓ : ℕ} (f : Fin ℓ ↪ Fin L) : I ⊕ Fin ℓ ↪ I ⊕ Fin L :=
  (Function.Embedding.refl I).sumMap f

/-- The parameters of the order are those of its colours. -/
theorem finP_Q_orderColours (a b : I ⊕ Fin ℓ) : (finP P (lam ∘ f)).Q a b =
    (finP P lam).Q (orderColours I f a) (orderColours I f b) := by
  rcases a with i | m <;> rcases b with j | m' <;>
    simp [finP, extParams, Canon.Stendhal.redParameters, KLRParameters.comap,
      Canon.Stendhal.finColour, Canon.Stendhal.redValue, Fin.val_inj, f.injective.eq_iff]

variable {P lam f n}

/-- The lists with the colours of the order in its order are the ordered lists. -/
theorem map_mem_orderLists_iff (l : List (I ⊕ Fin ℓ)) :
    l.map (orderColours I f) ∈ orderLists (redColours I L) (orderList (I := I) f) ↔
      l ∈ orderedLists I ℓ := by
  have h : ∀ l : List (I ⊕ Fin ℓ), redPart (redColours I L) (l.map (orderColours I f)) =
      (l.filterMap Sum.getRight?).map fun m => Sum.inr (f m) := fun l => by
    induction l with
    | nil => rfl
    | cons c l ih =>
      rcases c with i | m <;> simp [redPart, orderColours, redColours] at ih ⊢ <;> exact ih
  show redPart _ _ = orderList f ↔ l.filterMap Sum.getRight? = List.finRange ℓ
  rw [h, orderList]
  exact (List.map_injective_iff.2 fun a b e => f.injective (Sum.inr_injective e)).eq_iff

/-- The letters of the lists of the order are colours of it. -/
theorem mem_range_of_mem_orderLists {l : List (I ⊕ Fin L)}
    (hl : l ∈ orderLists (redColours I L) (orderList (I := I) f)) {c : I ⊕ Fin L} (hc : c ∈ l) :
    c ∈ Set.range (orderColours I f) := by
  rcases c with i | m
  · exact ⟨Sum.inl i, rfl⟩
  · have hm : (Sum.inr m : I ⊕ Fin L) ∈ orderList (I := I) f := by
      rw [← show redPart _ l = orderList f from hl]
      exact List.mem_filter.2 ⟨hc, by simp [redColours]⟩
    obtain ⟨m', -, h⟩ := List.mem_map.1 hm
    exact ⟨Sum.inr m', h⟩

/-- The red colours of the order. -/
theorem preimage_redColours : orderColours I f ⁻¹' redColours I L = redColours I ℓ := by
  ext c
  rcases c with i | m <;> simp [orderColours, redColours]

/-- The cut polynomials are those of the cyclotomic quotient of the levels. -/
theorem cutPoly_redColours : cutPoly k (redColours I ℓ) = finPoly k :=
  funext fun c => by rcases c with i | m <;> simp [cutPoly, finPoly, redColours]

variable [Fintype I]

omit [Fintype I] in
/-- The dots on red strands in the weights of triples. -/
theorem redDots_apply_finContent {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = n) (lam' : Fin ℓ → I → ℕ)
    (m : Fin ℓ) : Canon.Stendhal.redDots P lam' n m (Canon.Stendhal.finContent ν h) =
      redDots (finP P lam') n (Sum.inr m) (Canon.Stendhal.finContent ν h) := by
  refine (Canon.Stendhal.finRelabel P lam' ν h).injective ?_
  rw [Canon.Stendhal.finRelabel_redDots h, redDots, map_sum, Canon.Stendhal.redDot]
  refine (Fintype.sum_equiv (seqEquiv (Canon.Stendhal.finColour I ℓ)
    (Canon.Stendhal.mapDomain_finContent ν h)) _ _ fun s => ?_).symm
  rw [map_mul, Canon.Stendhal.finRelabel, relabel_x, relabel_e, seqEquiv_val]
  congr 2
  convert (idxOf_map_of_injective _ (Canon.Stendhal.finColour I ℓ).injective (Sum.inr m) s.1).symm
    using 2
  · exact lawful_beq_subsingleton _ _
  · rfl

/-- The cut ideal vanishes in `T^λ`. -/
theorem sizeCornerMap_eq_zero_of_mem_cutIdeal {lam' : Fin ℓ → I → ℕ} (ν : I →₀ ℕ)
    {r : SizeAlgebra (finP P lam') n} (hr : r ∈ cutIdeal (finP P lam') (redColours I ℓ) n) :
    sizeCornerMap P lam' ν n r = 0 := by
  refine cutIdeal_induction (motive := fun r => sizeCornerMap P lam' ν n r = 0) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) ?_ hr
  intro u g hg s
  obtain rfl | ⟨c, ⟨m, rfl⟩, rfl⟩ := hg
  · refine Canon.Stendhal.sizeCornerMap_eq_zero_of_mem (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ ?_))
    rw [cutPoly_redColours]
    exact bottom_mem_cyclotomicIdeal
  · by_cases h : KLR.size ν + ℓ = n
    swap
    · rw [Canon.Stendhal.sizeCornerMap_of_ne h, LinearMap.zero_apply]
    have hν : (Canon.Stendhal.finContent (ℓ := ℓ) ν h).1 (Sum.inr m) ≤ 1 := by
      simp [Canon.Stendhal.finContent, Finsupp.mapDomain_of_notMem_range, Finsupp.single_apply]
    refine Eq.trans ?_ (Canon.Stendhal.sizeCornerMap_mul_redDots (u * s) m)
    simp only [Canon.Stendhal.sizeCornerMap_apply h, Pi.mul_apply]
    rw [redDots_apply_finContent h, mul_assoc, (redDots_comm hν _).eq, mul_assoc]

/-- In the corner of the ordered lists what vanishes in every level lies in the cut ideal. -/
theorem mem_cutIdeal_of_levelMap {lam' : Fin ℓ → I → ℕ} {r : SizeAlgebra (finP P lam') n}
    (hr : cornerIdem (finP P lam') n (orderedLists I ℓ) * r *
      cornerIdem (finP P lam') n (orderedLists I ℓ) = r)
    (h : Canon.Stendhal.Components.levelMap P lam' n
      (cyclotomicMk (finP P lam') n (finPoly k) r) = 0) :
    r ∈ cutIdeal (finP P lam') (redColours I ℓ) n := by
  set ε := cornerIdem (finP P lam') n (orderedLists I ℓ) with hε
  have hle : ∀ w, cyclotomicMk (finP P lam') n (finPoly k) w = 0 →
      w ∈ cutIdeal (finP P lam') (redColours I ℓ) n := fun w hw =>
    cyclotomicIdeal_le_cutIdeal (cutPoly_redColours (k := k) (I := I) ▸ cyclotomicMk_eq_zero.1 hw)
  have hdots : ∀ m, Canon.Stendhal.redDots P lam' n m * ε ∈
      cutIdeal (finP P lam') (redColours I ℓ) n := fun m => by
    have heq : Canon.Stendhal.redDots P lam' n m * ε =
        redDots (finP P lam') n (Sum.inr m) * ε := funext fun μ => by
      by_cases hμ : ∃ ν h, Canon.Stendhal.finContent (ℓ := ℓ) ν h = μ
      · obtain ⟨ν, hν, rfl⟩ := hμ
        rw [Pi.mul_apply, Pi.mul_apply, redDots_apply_finContent hν]
      · rw [Pi.mul_apply, Pi.mul_apply, hε,
          Canon.Stendhal.Components.cornerIdem_apply_eq_zero fun ν h e => hμ ⟨ν, h, e⟩,
          mul_zero, mul_zero]
    rw [heq]
    exact Ideal.mul_mem_right _ _
      (mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨_, ⟨m, rfl⟩, rfl⟩))
  suffices key : ∀ y ∈ Canon.Stendhal.redDotMultiples P lam' n,
      ∀ w, cyclotomicMk (finP P lam') n (finPoly k) w = y →
        w * ε ∈ cutIdeal (finP P lam') (redColours I ℓ) n by
    have h1 := key _ (Canon.Stendhal.Components.levelMap_eq_zero_iff.1 h) (ε * r * ε) (by
      rw [map_mul, map_mul]; rfl)
    rwa [mul_assoc _ ε ε, cornerIdem_mul_self, hr] at h1
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨W, m, rfl⟩ := hy
    intro w hw
    obtain ⟨W, rfl⟩ := cyclotomicMk_surjective W
    have h1 := Ideal.mul_mem_right ε _
      (hle (w - W * Canon.Stendhal.redDots P lam' n m) (by rw [map_sub, hw, map_mul, sub_self]))
    rw [sub_mul, mul_assoc] at h1
    simpa using add_mem h1 (Ideal.mul_mem_left _ W (hdots m))
  | zero => exact fun w hw => Ideal.mul_mem_right _ _ (hle w hw)
  | add y z _ _ hy hz =>
    intro w hw
    obtain ⟨a, rfl⟩ := cyclotomicMk_surjective y
    obtain ⟨b, rfl⟩ := cyclotomicMk_surjective z
    have h1 := Ideal.mul_mem_right ε _ (hle (w - (a + b)) (by rw [map_sub, hw, map_add, sub_self]))
    rw [sub_mul, add_mul] at h1
    simpa using add_mem h1 (add_mem (hy a rfl) (hz b rfl))
  | smul c y _ hy =>
    intro w hw
    obtain ⟨a, rfl⟩ := cyclotomicMk_surjective y
    have h1 := Ideal.mul_mem_right ε _ (hle (w - c • a) (by rw [map_sub, hw, map_smul, sub_self]))
    rw [sub_mul, smul_mul_assoc] at h1
    have h2 := Submodule.smul_of_tower_mem (cutIdeal (finP P lam') (redColours I ℓ) n) c (hy a rfl)
    simpa using add_mem h1 h2

variable (P lam f n) in
/-- The map of the diagrams modulo the cut ideal to a level of the tower of the labels `λ ∘ f`. -/
def orderLevel : CutAlgebra (finP P lam) (redColours I L) n →ₗ[k]
    Canon.Stendhal.Components P (lam ∘ f) :=
  Submodule.liftQ ((cutIdeal (finP P lam) (redColours I L) n).restrictScalars k)
    (Canon.Stendhal.Components.levelMap P (lam ∘ f) n ∘ₗ
      (cyclotomicMk (finP P (lam ∘ f)) n (finPoly k)).toLinearMap ∘ₗ
        (rangeMap (finP_Q_orderColours P lam f) n).toLinearMap)
    fun _ hr => LinearMap.mem_ker.2 (funext fun ν =>
      (Canon.Stendhal.Components.levelMap_mk _ ν).trans
        (sizeCornerMap_eq_zero_of_mem_cutIdeal ν (preimage_redColours (I := I) (f := f) ▸
          rangeMap_mem_cutIdeal (finP_Q_orderColours P lam f) hr)))

/-- The map on a class. -/
theorem orderLevel_cutMap (r : SizeAlgebra (finP P lam) n) :
    orderLevel P lam f n (cutMap (finP P lam) (redColours I L) n r) =
      Canon.Stendhal.Components.levelMap P (lam ∘ f) n (cyclotomicMk (finP P (lam ∘ f)) n
        (finPoly k) (rangeMap (finP_Q_orderColours P lam f) n r)) :=
  rfl

variable (P lam f n) in
/-- The idempotent of the order modulo the cut ideal. -/
abbrev orderCorner : CutAlgebra (finP P lam) (redColours I L) n :=
  cutMap (finP P lam) (redColours I L) n
    (cornerIdem (finP P lam) n (orderLists (redColours I L) (orderList f)))

omit [Fintype I] in
/-- The idempotent of the order goes to that of the ordered lists. -/
theorem rangeMap_orderIdem : rangeMap (finP_Q_orderColours P lam f) n
    (cornerIdem (finP P lam) n (orderLists (redColours I L) (orderList f))) =
      cornerIdem (finP P (lam ∘ f)) n (orderedLists I ℓ) := by
  rw [rangeMap_cornerIdem]
  exact cornerIdem_congr fun l _ => map_mem_orderLists_iff l

/-- The map is multiplicative through the idempotent of the order. -/
theorem orderLevel_mul (u v : CutAlgebra (finP P lam) (redColours I L) n) :
    orderLevel P lam f n (u * orderCorner P lam f n * v) =
      orderLevel P lam f n u * orderLevel P lam f n v := by
  obtain ⟨u, rfl⟩ := cutMap_surjective u
  obtain ⟨v, rfl⟩ := cutMap_surjective v
  rw [orderCorner, ← map_mul, ← map_mul, orderLevel_cutMap, orderLevel_cutMap, orderLevel_cutMap]
  simp only [map_mul (rangeMap (finP_Q_orderColours P lam f) n), rangeMap_orderIdem,
    map_mul (cyclotomicMk (finP P (lam ∘ f)) n (finPoly k))]
  exact Canon.Stendhal.Components.levelMap_mul _ _

/-- The map forgets the idempotent on either side. -/
theorem orderLevel_corner_mul_mul (u : CutAlgebra (finP P lam) (redColours I L) n) :
    orderLevel P lam f n (orderCorner P lam f n * u * orderCorner P lam f n) =
      orderLevel P lam f n u := by
  obtain ⟨u, rfl⟩ := cutMap_surjective u
  rw [orderCorner, ← map_mul, ← map_mul, orderLevel_cutMap, orderLevel_cutMap]
  simp only [map_mul (rangeMap (finP_Q_orderColours P lam f) n), rangeMap_orderIdem,
    map_mul (cyclotomicMk (finP P (lam ∘ f)) n (finPoly k))]
  exact Canon.Stendhal.Components.levelMap_levelCorner_mul_mul _

/-- **The map is one to one on the corner.** -/
theorem eq_zero_of_orderLevel {u : CutAlgebra (finP P lam) (redColours I L) n}
    (hu : orderCorner P lam f n * u * orderCorner P lam f n = u)
    (h : orderLevel P lam f n u = 0) : u = 0 := by
  obtain ⟨r, rfl⟩ := cutMap_surjective u
  set ε := cornerIdem (finP P lam) n (orderLists (redColours I L) (orderList f))
  rw [← hu, orderCorner, ← map_mul, ← map_mul, cutMap_eq_zero]
  refine mem_cutIdeal_of_rangeMap (finP_Q_orderColours P lam f)
    (fun l hl c hc => mem_range_of_mem_orderLists hl hc)
    (by rw [← mul_assoc, ← mul_assoc, cornerIdem_mul_self]) ?_
  rw [preimage_redColours, map_mul, map_mul, rangeMap_orderIdem]
  refine mem_cutIdeal_of_levelMap
    (by simp only [mul_assoc, cornerIdem_mul_self]
        simp only [← mul_assoc, cornerIdem_mul_self]) ?_
  simp only [map_mul (cyclotomicMk (finP P (lam ∘ f)) n (finPoly k))]
  exact (Canon.Stendhal.Components.levelMap_levelCorner_mul_mul _).trans h

/-- **The map is onto the level from the corner.** -/
theorem exists_orderLevel_eq (b : Canon.Stendhal.Components P (lam ∘ f)) :
    ∃ u, orderCorner P lam f n * u * orderCorner P lam f n = u ∧
      orderLevel P lam f n u = Canon.Stendhal.Components.levelIdem P (lam ∘ f) n * b := by
  obtain ⟨r, hr⟩ := Canon.Stendhal.Components.exists_levelMap_eq (n := n) b
  obtain ⟨r, rfl⟩ := cyclotomicMk_surjective r
  obtain ⟨r, rfl⟩ := rangeMap_surjective (finP_Q_orderColours P lam f) r
  refine ⟨orderCorner P lam f n * cutMap (finP P lam) (redColours I L) n r *
    orderCorner P lam f n, ?_, ?_⟩
  · have hid : orderCorner P lam f n * orderCorner P lam f n = orderCorner P lam f n := by
      rw [orderCorner, ← map_mul, cornerIdem_mul_self]
    simp only [mul_assoc, hid]
    simp only [← mul_assoc, hid]
  · rw [orderLevel_corner_mul_mul, orderLevel_cutMap, hr]

/-- **An added black strand goes to one.** -/
theorem orderLevel_cutAddLast (i : I) (u : CutAlgebra (finP P lam) (redColours I L) n) :
    orderLevel P lam f (n + 1)
        (cutAddLast (finP P lam) (redColours I L) n (Sum.inl i) u) =
      Canon.Stendhal.Components.shift P (lam ∘ f) i (orderLevel P lam f n u) := by
  obtain ⟨r, rfl⟩ := cutMap_surjective u
  rw [cutAddLast_cutMap, orderLevel_cutMap, orderLevel_cutMap,
    ← Canon.Stendhal.Components.levelMap_addStrandQuot_mul_colour, addStrandQuot_mk, ← map_mul]
  exact congrArg (fun z => Canon.Stendhal.Components.levelMap P (lam ∘ f) (n + 1)
    (cyclotomicMk _ (n + 1) (finPoly k) z))
      (rangeMap_addLast (finP_Q_orderColours P lam f) (Sum.inl i) r)

end FloerLinks.Webster.RedCut

end

import Canon.CobordismSingularities.Collar.Proofs.Front
import Canon.CobordismSingularities.Proofs.Looping.Generator
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Boundary

/-!
# Looping thickened cells

A family thickened by a looped direction stands at the time `1/2` of it, which the fold sends to
the new coordinate `0`.  So when the positions and vectors of the family vanish from the new
place on, looping a cell thickened by `c + 1` directions gives, on the nose, the cell thickened
by `c` directions, read along the arrow of the delooping.

## Main results

* `CobordismSingularities.Looping.foldGraph_thickenGraph`: folding a thickened triple.
* `CobordismSingularities.Looping.loopMap_frontPlain`: looping thickened structured cells.
* `CobordismSingularities.Looping.bdryLoopMap_frontFrBdry`: the same with free boundary.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Bundle CobordismLow
open CobordismSingularities.Collar

noncomputable section

namespace CobordismSingularities.Looping

variable {d d₀ c l q : ℕ}

section

variable {X : Type} {F : Type} {E : X → Type}

/-- The positions and vectors of a triple vanish from the place `p` on. -/
def IsFlatFrom (p : ℕ) (z : GraphInf F E d l) : Prop :=
  ∀ i, p ≤ i → z.1.1.1 i = 0 ∧ z.1.2.1 i = 0

/-- Inserting zero in a sequence vanishing from that place on changes nothing. -/
theorem insertInf_zero_eq {p : ℕ} {v : ℕ → ℝ} (h : ∀ i, p ≤ i → v i = 0) :
    insertInf p 0 v = v := by
  funext i
  rcases lt_trichotomy i p with hi | rfl | hi
  · exact insertInf_lt hi 0 v
  · rw [insertInf_self, h i le_rfl]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [insertInf_succ (by omega), h j (by omega), h (j + 1) (by omega)]

/-- Folding undoes thickening on triples vanishing from the new place on. -/
theorem foldGraph_thickenGraph {p : ℕ} {z : GraphInf F E d l} (hz : IsFlatFrom p z) :
    foldGraph p (thickenGraph z) = z := by
  have h1 : insertInf p (squash (1 / 2)) z.1.1.1 = z.1.1.1 := by
    rw [squash_half]
    exact insertInf_zero_eq fun i hi => (hz i hi).1
  have h2 : insertInf p (0 / (1 + ((1 : ℝ) / 2 - 1 / 2) ^ 2)) z.1.2.1 = z.1.2.1 := by
    rw [zero_div]
    exact insertInf_zero_eq fun i hi => (hz i hi).2
  exact Prod.ext (Prod.ext (Prod.ext h1 (Prod.ext
    (Fin.tail_cons (α := fun _ => ℝ) (1 / 2 : ℝ) z.1.1.2.1) rfl))
    (Prod.ext h2 (Fin.tail_cons (α := fun _ => ℝ) 0 z.1.2.2))) rfl

/-- The time `1/2` is in the first gap of the intervals of a looped direction. -/
theorem gap_gapIntervals_half {k : ℕ} {a : Fin k} (ha : (a : ℕ) = 0) (s : ExtSimplex l) :
    Gap (gapIntervals k l) a (1 / 2) s := by
  constructor
  · change (if ((a.castSucc : Fin (k + 1)) : ℕ) = 0 then (1 / 4 : ℝ) else 1) < 1 / 2
    rw [if_pos (by simpa using ha)]
    norm_num
  · change (1 / 2 : ℝ) < if ((a.succ : Fin (k + 1)) : ℕ) = 0 then (0 : ℝ) else 3 / 4
    rw [if_neg (by simp)]
    norm_num

/-- The part in the only gap of a thickened family is the family. -/
theorem image_foldGraph_thicken {p : ℕ} {k : ℕ} {a : Fin k} (ha : (a : ℕ) = 0)
    {G : Set (GraphInf F E d l)} (hG : ∀ z ∈ G, IsFlatFrom p z) :
    foldGraph p '' (thickenGraph '' G ∩ gapSet (gapIntervals k l) a) = G := by
  rw [Set.inter_eq_left.2 (by rintro _ ⟨z, -, rfl⟩; exact gap_gapIntervals_half ha _),
    Set.image_image, Set.image_congr fun z hz => foldGraph_thickenGraph (hG z hz), Set.image_id']

/-- The folded parts of a family thickened by `c + 1` directions are the family thickened by `c`
directions. -/
theorem foldSets_frontPair {p : ℕ} (hd : c + d₀ = d) (hd' : (c + 1) + d₀ = d + 1)
    (J : ℕ → ∀ k, IntSimplex k l) {k : Fin (d + 1) → ℕ} (hk : k 0 = 1)
    {G : Fin q → Set (GraphInf F E d₀ l)} (hG : ∀ β, ∀ z ∈ G β, IsFlatFrom p z)
    (γ : Fin (k 0 * q)) :
    foldSets p (frontPair hd' J k G).1 (frontPair hd' J k G).2 γ =
      frontGraph hd '' G (finProdFinEquiv.symm γ).2 := by
  show foldGraph p '' (frontGraph hd' '' G _ ∩ gapSet (frontIntervals J (c + 1) k 0) _) = _
  rw [frontIntervals_of_lt J k (by simp), frontGraph_succ hd hd', Set.image_comp]
  refine image_foldGraph_thicken (by omega) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hG _ z hz

/-- The arrow of the delooping sends the label to the label. -/
theorem cellArrow_fst_succ (K : Fin d → SimplexCategory) (β : Fin 1) (γ : Fin (1 * 1)) :
    (cellArrow K).1.hom.toFun β.succ = γ.succ := by
  refine Fin.ext ?_
  have e := congrArg Fin.val (congrFun (congrArg (fun f => Pointed.Hom.toFun f.hom)
    (SegalGamma.oneSmashRightIso.inv_hom_id_app (1 : ℕ))) β.succ)
  have h := SegalGamma.oneSmashRightIso_hom_app_hom_toFun_val 1
    ((SegalGamma.oneSmashRightIso.inv.app (1 : ℕ)).hom.toFun β.succ)
  have hβ : (β : ℕ) = 0 := by omega
  have hγ : (γ : ℕ) = 0 := by omega
  rw [Fin.val_succ, hγ]
  refine (h.symm.trans e).trans ?_
  show (β.succ : ℕ) = 0 + 1
  rw [Fin.val_succ, hβ]

/-- Read along the arrow of the delooping, the only graph is kept. -/
theorem iUnion_cellArrow (K : Fin d → SimplexCategory) (G : Fin 1 → Set (GraphInf F E d l))
    (γ : Fin (1 * 1)) :
    (⋃ β : Fin 1, ⋃ (_ : (cellArrow K).1.hom.toFun β.succ = γ.succ), G β) = G 0 := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨β, _, hz⟩ => Subsingleton.elim β 0 ▸ hz,
    fun hz => ⟨0, cellArrow_fst_succ K 0 γ, hz⟩⟩

end

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {J : ℕ → ∀ k, IntSimplex k l} {K : Fin d → SimplexCategory}
  {K₀ : Fin d₀ → ℕ}

/-- **Looping a thickened cell** gives the cell thickened by one direction less. -/
theorem loopMap_frontPlain (p : ℕ) (hnd : n ≤ d) (hd : c + d₀ = d)
    (hd' : (c + 1) + d₀ = d + 1)
    (hk' : ∀ i : Fin (d + 1), (i : ℕ) < c + 1 → 0 < ((consFunctor d).obj (⦋1⦌, K) i).len)
    (hK' : ∀ (i : Fin d₀) (j : Fin (d + 1)), (j : ℕ) = c + 1 + i →
      ((consFunctor d).obj (⦋1⦌, K) j).len = K₀ i)
    (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < (K i).len)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → (K j).len = K₀ i)
    (t : StableStrTuple F E n d₀ 1 K₀ l) (hI : t.1.1 = fun i : Fin d₀ => J i (K₀ i))
    (hG : ∀ β, ∀ z ∈ t.1.2 β, IsFlatFrom p z) :
    ((loopMap F E p hnd).app (arrowAt K)).app (op ⦋l⦌) (frontPlain hd' hk' hK' t hI) =
      (((Functor.uncurry.obj (PBordStrGamma F E n d)).map (cellArrow K)).app (op ⦋l⦌))
        (frontPlain hd hk hK t hI) := by
  refine Eq.trans (b := (frontPlain hd hk hK t hI).gamma (cellArrow K).1.hom.toFun) ?_
    (StableStrTuple.reindex_id _).symm
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun γ => ?_))
  · show frontIntervals J (c + 1) (fun j => ((consFunctor d).obj (⦋1⦌, K) j).len) i.succ =
      frontIntervals J c (fun j => (K j).len) i
    rw [frontIntervals_succ]
    exact thickenIntervals_succ _ i
  · refine (foldSets_frontPair hd hd' J (k := fun i => ((consFunctor d).obj (⦋1⦌, K) i).len) rfl
      hG γ).trans ((congrArg (fun β => frontGraph hd '' t.1.2 β) (Subsingleton.elim _ 0)).trans
        (iUnion_cellArrow K (fun β => frontGraph hd '' t.1.2 β) γ).symm)

/-- **Looping a thickened cell with free boundary** gives the cell thickened by one direction
less. -/
theorem bdryLoopMap_frontFrBdry {n : ℕ} (hnd : n + 1 ≤ d) (hd : c + d₀ = d)
    (hd' : (c + 1) + d₀ = d + 1)
    (hk' : ∀ i : Fin (d + 1), (i : ℕ) < c + 1 → 0 < ((consFunctor d).obj (⦋1⦌, K) i).len)
    (hK' : ∀ (i : Fin d₀) (j : Fin (d + 1)), (j : ℕ) = c + 1 + i →
      ((consFunctor d).obj (⦋1⦌, K) j).len = K₀ i)
    (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < (K i).len)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → (K j).len = K₀ i)
    (t : StableFrBdryTuple n d₀ 1 K₀ l) (hI : t.1.1.1 = fun i : Fin d₀ => J i (K₀ i))
    (hG : ∀ β, ∀ z ∈ t.1.1.2 β, IsFlatFrom 1 z) :
    ((bdryLoopMap n d hnd).app (arrowAt K)).app (op ⦋l⦌) (frontFrBdry hd' hk' hK' t hI) =
      (((Functor.uncurry.obj (PBordFrBdryGamma n d)).map (cellArrow K)).app (op ⦋l⦌))
        (frontFrBdry hd hk hK t hI) := by
  refine Eq.trans (b := (frontFrBdry hd hk hK t hI).gamma (cellArrow K).1.hom.toFun) ?_
    (Subtype.ext (StableBdryTuple.reindex_id _)).symm
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun γ => ?_)))
  · show frontIntervals J (c + 1) (fun j => ((consFunctor d).obj (⦋1⦌, K) j).len) i.succ =
      frontIntervals J c (fun j => (K j).len) i
    rw [frontIntervals_succ]
    exact thickenIntervals_succ _ i
  · refine (foldSets_frontPair hd hd' J (k := fun i => ((consFunctor d).obj (⦋1⦌, K) i).len) rfl
      hG γ).trans ((congrArg (fun β => frontGraph hd '' t.1.1.2 β) (Subsingleton.elim _ 0)).trans
        (iUnion_cellArrow K (fun β => frontGraph hd '' t.1.1.2 β) γ).symm)

end CobordismSingularities.Looping

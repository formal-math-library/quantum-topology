import Canon.CobordismSingularities.Collar.Proofs.Source
import Canon.CobordismSingularities.Proofs.Looping.Geometry.HeadSets
import Canon.CobordismSingularities.Proofs.Looping.Suspension

/-!
# The suspension of the bordisms with free boundary

A head `φ : ⦋e⦌ ⟶ ⦋1⦌` and a tuple in `d` directions give one in `d + 1` directions: it stands
at the time `1/2` of a first direction whose intervals are `[0, 1/4] ≤ [3/4, 1]` reindexed by
`φ`, and is cut to the box of these intervals, so a constant head gives the empty tuple.  This is
natural in the index, so the suspension of the bordisms with free boundary in `d` directions maps
to those in `d + 1` directions, and exact collars and supported boundaries are kept.

## Main definitions

* `CobordismSingularities.Looping.headTuple`: the tuple over a head.
* `CobordismSingularities.Looping.suspBdry`: the map of the bordisms with free boundary.
* `CobordismSingularities.Looping.suspSource`: its restriction to exact collars and supported
  boundaries.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismSingularities.Collar (gapIntervals thickenIntervals thickenGraph thickenFrBdry
  sourceSub)
open CobordismSingularities.Test (bdryDiagram IsCollared IsWallSupported wallTriple)

noncomputable section

namespace CobordismSingularities.Looping

variable {n d l l' q q' : ℕ} {k k' : Fin (d + 1) → ℕ}

/-! ### Tuples with free boundary -/

/-- The tuple with free boundary over a head exists. -/
theorem exists_headTuple (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableFrBdryTuple n d q (fun i => k i.succ) l) :
    ∃ τ : StableFrBdryTuple n (d + 1) q k l, τ.1.1 =
      (headIntervals φ p.1.1.1, fun β => headGraph φ p.1.1.1 (p.1.1.2 β)) := by
  let k₁ : Fin (d + 1) → ℕ := Fin.cases 1 fun i => k i.succ
  let g : ∀ i, Fin (k i + 1) →o Fin (k₁ i + 1) := Fin.cases φ fun _ => OrderHom.id
  refine ⟨(thickenFrBdry (k := k₁) Nat.one_pos p).reindex g, ?_⟩
  have e : (fun i => (thickenIntervals k₁ p.1.1.1 i).reindex (g i)) =
      headIntervals φ p.1.1.1 := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [headIntervals_succ]
      exact (congrArg (fun J => J.reindex (g i.succ))
        (Collar.thickenIntervals_succ (k := k₁) p.1.1.1 i)).trans (IntSimplex.ext rfl rfl)
  refine Prod.ext e (funext fun β => ?_)
  show thickenGraph '' _ ∩ {z | z.1.1.2 ∈ boxFamily fun i =>
    (thickenIntervals k₁ p.1.1.1 i).reindex (g i)} = _
  rw [e]
  rfl

/-- The tuple with free boundary over a head. -/
def headTuple (φ : Fin (k 0 + 1) →o Fin 2) (p : StableFrBdryTuple n d q (fun i => k i.succ) l) :
    StableFrBdryTuple n (d + 1) q k l :=
  ⟨⟨(headIntervals φ p.1.1.1, fun β => headGraph φ p.1.1.1 (p.1.1.2 β)), by
    obtain ⟨τ, hτ⟩ := exists_headTuple φ p
    rw [← hτ]
    exact τ.1.2⟩, fun β z hz h0 => by
      obtain ⟨⟨w, hw, rfl⟩, -⟩ := hz
      exact p.2 β w hw h0⟩

/-- Over a constant head only the intervals of a tuple count. -/
theorem headTuple_congr_of_const {φ : Fin (k 0 + 1) →o Fin 2} {a : Fin 2} (hφ : ∀ v, φ v = a)
    {p p' : StableFrBdryTuple n d q (fun i => k i.succ) l} (h : p'.1.1.1 = p.1.1.1) :
    headTuple φ p' = headTuple φ p := by
  refine Subtype.ext (Subtype.ext (Prod.ext (congrArg (headIntervals φ) h) (funext fun β => ?_)))
  show headGraph φ _ _ = headGraph φ _ _
  rw [headGraph_of_const hφ, headGraph_of_const hφ]

/-- The tuple over a head follows changes of the parameter. -/
theorem headTuple_spatial (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableFrBdryTuple n d q (fun i => k i.succ) l) (f : Fin (l' + 1) → Fin (l + 1)) :
    headTuple φ (p.spatial f) = (headTuple φ p).spatial f :=
  Subtype.ext (Subtype.ext (Prod.ext (headIntervals_spatial φ _ f).symm
    (funext fun _ => (headGraph_spatial φ _ f _).symm)))

/-- The tuple over a head follows reindexing. -/
theorem headTuple_reindex (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableFrBdryTuple n d q (fun i => k i.succ) l)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    headTuple (φ.comp (g 0)) (p.reindex fun i => g i.succ) = (headTuple φ p).reindex g :=
  Subtype.ext (Subtype.ext (Prod.ext (headIntervals_reindex φ _ g).symm
    (funext fun _ => (headGraph_reindex φ _ g _).symm)))

/-- The tuple over a head follows the pointed maps. -/
theorem headTuple_gamma (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableFrBdryTuple n d q (fun i => k i.succ) l) (f : Fin (q + 1) → Fin (q' + 1)) :
    headTuple φ (p.gamma f) = (headTuple φ p).gamma f :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ =>
    (headGraph_iUnion φ _ _).trans (Set.iUnion_congr fun _ => headGraph_iUnion φ _ _))))

/-- The zero map keeps the intervals. -/
theorem intervals_map_zeroMap {Y : Index d} {L : SimplexCategoryᵒᵖ}
    (a : ((bdryDiagram n d).obj Y).obj L) :
    (((bdryDiagram n d).map ((zeroMap d).app Y)).app L a).1.1.1 = a.1.1.1 :=
  funext fun _ => IntSimplex.ext rfl rfl

/-- A value moved by the zero map gives the same tuple over its head. -/
theorem headTuple_fixHead {X : Index (d + 1)} {L : SimplexCategoryᵒᵖ}
    (φ : X.2.unop 0 ⟶ ⦋1⦌) (a : ((bdryDiagram n d).obj ((tailIndex d).obj X)).obj L) :
    headTuple (k := fun i => (X.2.unop i).len) φ.toOrderHom (fixHead (bdryDiagram n d) φ a) =
      headTuple (k := fun i => (X.2.unop i).len) φ.toOrderHom a := by
  by_cases h : IsConstHead φ
  · rw [fixHead_of_isConstHead h]
    obtain ⟨b, hb⟩ := h
    exact headTuple_congr_of_const hb (intervals_map_zeroMap a)
  · rw [fixHead_of_not h]

/-- **The suspension of the bordisms with free boundary** maps to those in one more direction. -/
def suspBdry (n d : ℕ) : (arrowSusp d).obj (bdryDiagram n d) ⟶ bdryDiagram n (d + 1) where
  app X :=
    { app := fun L => ↾fun p : HeadPair (bdryDiagram n d) X L =>
        headTuple (k := fun i => (X.2.unop i).len) p.1.1.toOrderHom p.1.2
      naturality := fun L L' f => by
        ext p : 3
        exact headTuple_spatial (k := fun i => (X.2.unop i).len) p.1.1.toOrderHom p.1.2
          f.unop.toOrderHom }
  naturality X X' f := by
    ext L p : 4
    refine (headTuple_fixHead _ _).trans ?_
    refine (headTuple_reindex (k := fun i => (X.2.unop i).len) p.1.1.toOrderHom _
      fun i => (f.2.unop i).toOrderHom).trans ?_
    exact congrArg (StableFrBdryTuple.reindex _)
      (headTuple_gamma (k := fun i => (X.2.unop i).len) p.1.1.toOrderHom p.1.2 _)

/-! ### Exact collars and supported boundaries -/

/-- A graph over a head has an exact collar if the graph has one. -/
theorem isCollared_headGraph (φ : Fin (k 0 + 1) →o Fin 2)
    {I : ∀ i : Fin d, IntSimplex (k i.succ) l} {G : Set (CobordismProgram.Fold.FrGraph n d l)}
    (h : IsCollared I G) : IsCollared (headIntervals φ I) (headGraph φ I G) := by
  obtain ⟨ε, hc, hpos, hε⟩ := h
  have ht : Continuous fun x : (Fin (d + 1) → ℝ) × ExtSimplex l =>
      ((fun i => x.1 i.succ, x.2) : (Fin d → ℝ) × ExtSimplex l) :=
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd
  refine ⟨fun x => ε (fun i => x.1 i.succ, x.2),
    hc.comp ht.continuousOn fun x hx => tail_mem_boxFamily hx,
    fun x hx => hpos _ (tail_mem_boxFamily hx), fun z hz hlt => ?_⟩
  let w : CobordismProgram.Fold.FrGraph n d l :=
    (((z.1.1.1, (fun i => z.1.1.2.1 i.succ, z.1.1.2.2)), (z.1.2.1, fun i => z.1.2.2 i.succ)), z.2)
  have hw := hε w (tail_mem_boxFamily hz) hlt
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, -⟩
    have e : w = v := by simp [w, thickenGraph]
    obtain ⟨h1, h2, h3⟩ := hw.1 (e.symm ▸ hv)
    exact ⟨h1, h2, ⟨wallTriple w, h3, by rw [e]; rfl⟩, hz⟩
  · rintro ⟨h1, h2, ⟨v, hv, e⟩, -⟩
    obtain ⟨⟨⟨v1, v2, v3⟩, v4, v5⟩, v6⟩ := v
    obtain ⟨⟨⟨z1, z2, z3⟩, z4, z5⟩, z6⟩ := z
    simp only [thickenGraph, wallTriple, Prod.mk.injEq] at e
    obtain ⟨⟨⟨e1, e2, e3⟩, e4, e5⟩, e6⟩ := e
    subst e1 e2 e3 e4 e5 e6
    refine ⟨⟨w, hw.2 ⟨h1, h2, ?_⟩, ?_⟩, hz⟩
    · exact hv
    · simp [w, thickenGraph]

/-- A graph over a head has a supported boundary if the graph has one. -/
theorem isWallSupported_headGraph (φ : Fin (k 0 + 1) →o Fin 2)
    {I : ∀ i : Fin d, IntSimplex (k i.succ) l} {G : Set (CobordismProgram.Fold.FrGraph n d l)}
    (h : IsWallSupported G) : IsWallSupported (headGraph φ I G) := by
  rintro _ ⟨⟨w, hw, rfl⟩, -⟩ h0 i hi
  exact h w hw h0 i hi

/-- The tuples over heads of tuples with exact collar and supported boundary have them. -/
theorem mem_sourceSub_suspBdry (n d : ℕ) {X : Index (d + 1)} {L : SimplexCategoryᵒᵖ}
    (p : (((arrowSusp d).obj (sourceSub n d).toDiagram).obj X).obj L) :
    (sourceSub n (d + 1)).Mem
      ((((arrowSusp d).map (sourceSub n d).ι ≫ suspBdry n d).app X).app L p) :=
  ⟨fun β => isCollared_headGraph _ (p.1.2.2.1 β),
    fun β => isWallSupported_headGraph _ (p.1.2.2.2 β)⟩

/-- **The suspension of the bordisms with exact collar and supported boundary** maps to those in
one more direction. -/
def suspSource (n d : ℕ) :
    (arrowSusp d).obj (sourceSub n d).toDiagram ⟶ (sourceSub n (d + 1)).toDiagram :=
  Sub.lift ((arrowSusp d).map (sourceSub n d).ι ≫ suspBdry n d) (sourceSub n (d + 1))
    fun p => mem_sourceSub_suspBdry n d p

/-- It is the map of all bordisms with free boundary. -/
theorem suspSource_ι (n d : ℕ) : suspSource n d ≫ (sourceSub n (d + 1)).ι =
    (arrowSusp d).map (sourceSub n d).ι ≫ suspBdry n d :=
  rfl

end CobordismSingularities.Looping

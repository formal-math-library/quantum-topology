import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Lemmas.Bordism.Higher.ClosedVertices
import Canon.Lemmas.Bordism.Higher.LoopedEmptyBoundary
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.Bordism.Higher.ClosedManifoldLoop

/-!
# Framed bordisms with empty boundary, and loops over closed framed manifolds

In the framed bordisms, extended by a constant last direction, a tuple has empty boundary in the
other directions exactly when none of its points lies over an interval.  Such tuples form a
componentwise inclusion, the empty tuples contract to any of them, and a closed framed manifold
has empty boundary, so it is the cell under a loop at any empty tuple.

## Main definitions and results

* `HigherBord.extendedFrGamma n`: the `Γ`-object that is looped.
* `HigherBord.extendedFrGamma.hasEmptyBoundary_iff`: the description by points.
* `HigherBord.extendedFrGamma.contraction e`: the contraction of the empty tuples to `e`.
* `HigherBord.exists_loop_isClosedFramedManifold`: the loops over closed framed manifolds.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {n : ℕ}

/-- The framed bordisms, extended by a constant direction placed after the others. -/
abbrev extendedFrGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + n) :=
  (frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n) ⋙ renumberFunctor n

/-- The direction of the extended bordisms in the place of a direction of the bordisms. -/
abbrev loopDir (b : Fin n) : Fin (1 + n) := Fin.cast (Nat.add_comm n 1) b.castSucc

/-- The family of intervals that is constant at an interval. -/
def IntSimplex.constAt (I : IntSimplex 0 0) (k l : ℕ) : IntSimplex k l :=
  (I.reindex ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).spatial fun _ => 0

/-- Constant families restrict to constant families. -/
theorem IntSimplex.constAt_spatial (I : IntSimplex 0 0) (k : ℕ) {l m : ℕ}
    (f : Fin (m + 1) → Fin (l + 1)) :
    (I.constAt k l).spatial f = I.constAt k m :=
  (IntSimplex.spatial_comp f (fun _ => 0) _).symm

/-- A family of bordisms whose vertex avoids the intervals avoids them. -/
theorem PBordGamma.forall_notMem_intervals_of_map {N d m : ℕ}
    {M : (Fin d → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
    (p : (((PBordGamma N d).obj m).obj M).obj L) (v : L ⟶ L')
    (hv : ∀ (i : Fin d) (j : Fin ((M.unop i).len + 1)) (β : Fin m),
      ∀ x ∈ total ((((PBordGamma N d).obj m).obj M).map v p) β,
        ¬((intervals ((((PBordGamma N d).obj m).obj M).map v p) i).a j x.2.2 < x.2.1 i ∧
          x.2.1 i < (intervals ((((PBordGamma N d).obj m).obj M).map v p) i).b j x.2.2))
    (i : Fin d) (j : Fin ((M.unop i).len + 1)) (β : Fin m) :
    ∀ x ∈ total p β,
      ¬((intervals p i).a j x.2.2 < x.2.1 i ∧ x.2.1 i < (intervals p i).b j x.2.2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 0 + k := ⟨d, (Nat.zero_add d).symm⟩
  exact (hasEmptyBoundary_iff p).1
    (hasEmptyBoundary_of_map p v ((hasEmptyBoundary_iff _).2 fun i _ => hv i)) i
    (i.isLt.trans_le (Nat.zero_add k).le) j β

namespace extendedFrGamma

variable {m : ℕ} {M : (Fin (1 + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- Forgetting the entries of a tuple leaves nothing in them. -/
theorem graph_noEntries (p : (((extendedFrGamma.{w} n).obj m).obj M).obj L) (β : Fin m) :
    (ULift.down (((noEntries (extendedFrGamma.{w} n) m).app M).app L p)).1.2 β = ∅ :=
  Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0

/-- A tuple has empty boundary exactly when no point of it lies over an interval. -/
theorem hasEmptyBoundary_iff (p : (((extendedFrGamma.{w} n).obj m).obj M).obj L) :
    HasEmptyBoundary n (extendedFrGamma.{w} n) m M L p ↔
      ∀ (b : Fin n) (j : Fin ((M.unop (loopDir b)).len + 1)) (β : Fin m),
        ∀ z ∈ p.down.1.2 β, ¬((p.down.1.1 b).a j z.1.1.2.2 < z.1.1.2.1 b ∧
          z.1.1.2.1 b < (p.down.1.1 b).b j z.1.1.2.2) := by
  constructor
  · intro h b j β z hz hj
    have hg : ∀ a : Fin (1 + n), ∃ (M' : SimplexCategory) (g : M' ⟶ M.unop a),
        (a = loopDir b → g.toOrderHom 0 = (j : ℕ) ∧ ∀ y y', g.toOrderHom y = g.toOrderHom y') ∧
        (a ≠ loopDir b → (g.toOrderHom 0 : ℕ) = 0 ∧
          (g.toOrderHom (Fin.last _) : ℕ) = (M.unop a).len) := by
      intro a
      by_cases ha : a = loopDir b
      · subst ha
        exact ⟨⦋0⦌, SimplexCategory.const _ _ j, fun _ => ⟨rfl, fun _ _ => rfl⟩,
          fun h => absurd rfl h⟩
      · exact ⟨_, 𝟙 _, fun h => absurd h ha, fun _ => ⟨rfl, rfl⟩⟩
    choose M' g hgb hga using hg
    have hbox : ∀ a : Fin n, (p.down.1.1 a).a ((g (loopDir a)).toOrderHom 0) z.1.1.2.2 <
        z.1.1.2.1 a ∧ z.1.1.2.1 a <
          (p.down.1.1 a).b ((g (loopDir a)).toOrderHom (Fin.last _)) z.1.1.2.2 := by
      intro a
      by_cases ha : loopDir a = loopDir b
      · obtain rfl : a = b := Fin.ext (congrArg Fin.val ha :)
        obtain ⟨e, hc⟩ := hgb _ rfl
        rw [hc (Fin.last _) 0, show (g (loopDir a)).toOrderHom 0 = j from Fin.ext e]
        exact hj
      · obtain ⟨r, hr⟩ := p.down.2.1
        obtain ⟨σ, hI, hG⟩ := hr β
        obtain ⟨q, rfl⟩ := hG.symm.subset hz
        obtain ⟨e0, e1⟩ := hga _ ha
        have hs := σ.subset_box q.1.1 q.2.1 a
        rw [hI] at hs
        exact ⟨lt_of_eq_of_lt (congrArg (fun c => (p.down.1.1 a).a c _) (Fin.ext e0)) hs.1,
          lt_of_lt_of_eq hs.2 (congrArg (fun c => (p.down.1.1 a).b c _) (Fin.ext e1)).symm⟩
    have hmem : z ∈ (ULift.down (((((extendedFrGamma.{w} n).obj m)).map
        (Quiver.Hom.op g : M ⟶ op M')).app L p)).1.2 β := ⟨hz, hbox⟩
    exact Set.notMem_empty z (((congrArg (fun q => (ULift.down q).1.2 β)
      (h (op M') (Quiver.Hom.op g) (loopDir b) b.isLt (hgb _ rfl).2)).symm.trans
        (graph_noEntries _ β)) ▸ hmem)
  · intro h M' φ i hi hφ
    obtain ⟨b, rfl⟩ : ∃ b : Fin n, i = loopDir b := ⟨⟨i, hi⟩, rfl⟩
    refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    rw [graph_noEntries]
    refine (Set.eq_empty_iff_forall_notMem.2 ?_).symm
    rintro z ⟨hz, hbox⟩
    refine h b ((φ.unop (loopDir b)).toOrderHom 0) β z hz ⟨(hbox b).1, ?_⟩
    have h2 := (hbox b).2
    change z.1.1.2.1 b < (p.down.1.1 b).b ((φ.unop (loopDir b)).toOrderHom (Fin.last _)) _ at h2
    rwa [hφ (Fin.last _) 0] at h2

/-- The tuples with empty boundary form a componentwise inclusion. -/
theorem isComponentwiseMono_emptyBoundaryIncl (m : SegalGamma)
    (M : (Fin (1 + n) → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono (((emptyBoundaryIncl n (extendedFrGamma.{w} n)).app m).app M) := by
  refine ⟨fun _ _ _ h => Subtype.ext h, fun L s v ⟨⟨_, hw⟩, e⟩ => ⟨⟨s, ?_⟩, rfl⟩⟩
  rw [hasEmptyBoundary_iff]
  intro b j β z hz hj
  refine PBordGamma.forall_notMem_intervals_of_map
    (((((PBordFrGamma.forget n n).app m).app _).app (op L)) s.down) v.op ?_ b j β z.1.1
    ⟨z, hz, rfl⟩ hj
  intro i j' β' x hx
  rw [← NatTrans.naturality_apply (((PBordFrGamma.forget n n).app m).app _) v.op s.down] at hx ⊢
  obtain ⟨z', hz', rfl⟩ := hx
  exact (hasEmptyBoundary_iff _).1 (e.subst (motive := fun q =>
    HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌) q) hw) i j' β' z' hz'

/-- The contraction of the empty tuples to one of them, by convex combinations of the
intervals. -/
def contraction (e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj) :
    Contraction ((extendedFrGamma.{w} n).obj (0 : ℕ)) e where
  homotopy M :=
    { app := fun L => TypeCat.ofHom fun p => ULift.up
        ⟨(fun b => IntSimplex.conv
            (fun j => (((SSet.stdSimplex.objEquiv p.1).toOrderHom j : ℕ) : ℝ))
            (p.2.down.1.1 b) ((e.down.1.1 b).constAt _ _),
          fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
      naturality := fun L L' f => by
        ext p : 3
        refine ULift.ext _ _ (Subtype.ext (Prod.ext (funext fun b => ?_)
          (funext fun β : Fin 0 => β.elim0)))
        refine Eq.trans ?_ (IntSimplex.conv_spatial f.unop.toOrderHom
          (fun j => (((SSet.stdSimplex.objEquiv p.1).toOrderHom j : ℕ) : ℝ))
          (p.2.down.1.1 b) ((e.down.1.1 b).constAt _ _)).symm
        rw [IntSimplex.constAt_spatial]
        rfl }
  naturality φ := by
    ext L p
    exact ULift.ext _ _ (Subtype.ext (Prod.ext rfl (funext fun β : Fin 0 => β.elim0)))
  incl_zero M := by
    ext L p
    exact ULift.ext _ _ (Subtype.ext (Prod.ext
      (funext fun b => IntSimplex.conv_eq_left
        (c := fun j =>
          (((SSet.stdSimplex.objEquiv ((pathSpace.incl _ 0).app L p).1).toOrderHom j : ℕ) : ℝ))
        (fun _ => Nat.cast_zero) (p.down.1.1 b) _)
      (funext fun β : Fin 0 => β.elim0)))
  incl_one M := by
    ext L p
    exact ULift.ext _ _ (Subtype.ext (Prod.ext
      (funext fun b => IntSimplex.conv_eq_right
        (c := fun j =>
          (((SSet.stdSimplex.objEquiv ((pathSpace.incl _ 1).app L p).1).toOrderHom j : ℕ) : ℝ))
        (fun _ => Nat.cast_one) (p.down.1.1 b) _)
      (funext fun β : Fin 0 => β.elim0)))
  base M := by
    ext L p
    exact ULift.ext _ _ (Subtype.ext (Prod.ext (funext fun b => IntSimplex.conv_self _ _)
      (funext fun β : Fin 0 => β.elim0)))

variable [NeZero n] {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W]
  [BoundarylessManifold (𝓡∂ n) W]
  {F : (x : W) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- A closed framed manifold has empty boundary. -/
theorem hasEmptyBoundary_of_isClosedFramedManifold
    (p : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj M) _⦋0⦌)
    (hp : PBordFrGamma.IsClosedFramedManifold
      (K := fun b => M.unop (loopDir b)) (ULift.down p) W F) :
    HasEmptyBoundary n (extendedFrGamma.{w} n) (1 : ℕ) M (op ⦋0⦌) p := by
  rw [hasEmptyBoundary_iff]
  obtain ⟨hlen, -, r, j, -, -, -, hsupp, hbtw, -⟩ := hp
  intro b c β z hz hc
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨x, hx⟩ := hsupp.subset ⟨z, hz, rfl⟩
  have hx' : z.1.1.2 = ((j x).2, ExtSimplex.vertex 0) := congrArg Prod.snd hx.symm
  rw [hx'] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases h0 : c = 0
  · subst h0
    exact absurd (hbtw x b).1 (not_lt.2 h2.le)
  · obtain rfl : c = Fin.last _ := Fin.ext (by
      have hl : (M.unop (loopDir b)).len = 1 := hlen b
      have := c.isLt
      have hc0 : (c : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      simp only [Fin.val_last]
      omega)
    exact absurd (hbtw x b).2 (not_lt.2 h1.le)

end extendedFrGamma

variable [NeZero n] {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W]
  [BoundarylessManifold (𝓡∂ n) W]
  {F : (x : W) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

omit [NeZero n] in
/-- The multi-index under the cells of the loops is `(1, …, 1)`. -/
theorem loopIndex_loopDir (K : Fin 1 → SimplexCategory) :
    (fun b : Fin n => loopIndex n K (loopDir b)) = fun _ => ⦋1⦌ :=
  funext fun b => SimplexCategory.ext (len_loopIndex_of_lt n K _ b.isLt)

/-- At every empty tuple a closed framed manifold is the cell under a loop of framed
bordisms. -/
theorem exists_loop_isClosedFramedManifold
    (hF : Continuous fun q : W × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) W))
    (e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj) :
    ∃ γ₀ : ((nFoldLoopGamma n (frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n)
        e).obj (1 : ℕ)).Obj,
      PBordFrGamma.IsClosedFramedManifold
        (ULift.down ((iteratedLooping.toCell n _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) γ₀)) W F := by
  let A := extendedFrGamma.{w} n
  have hlevel : ∀ K : Fin n → SimplexCategory, K = (fun _ => ⦋1⦌) →
      ∃ p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
        PBordFrGamma.IsClosedFramedManifold p W F := by
    rintro _ rfl
    exact exists_isClosedFramedManifold hF
  obtain ⟨p, hp⟩ := hlevel _ (loopIndex_loopDir (zeroIndex 1))
  let q : ((emptyBoundary n A).obj (1 : ℕ)).obj (op (loopIndex n (zeroIndex 1))) _⦋0⦌ :=
    ⟨ULift.up p, extendedFrGamma.hasEmptyBoundary_of_isClosedFramedManifold _ hp⟩
  let l := ((cellLift n A (extendedFrGamma.contraction e)).app (1 : ℕ)).app (op (zeroIndex 1))
  let g := iteratedLoopingMap n ((emptyBoundaryIncl n A).app (1 : ℕ))
    (x := gammaBase (emptyBoundary n A) (emptyBoundaryObj n A e) (1 : ℕ))
    (y := gammaBase A e (1 : ℕ)) rfl
  have h1 := congrArg (fun t => (t.app (op (zeroIndex 1))).app (op ⦋0⦌) q)
    (cellLift_comp_cells n A (extendedFrGamma.contraction e) (1 : ℕ))
  have h2 := congrArg (fun t => t.app (op ⦋0⦌) (l.app (op ⦋0⦌) q))
    (iteratedLoopingMap_app_comp_toCell n ((emptyBoundaryIncl n A).app (1 : ℕ))
      (x := gammaBase (emptyBoundary n A) (emptyBoundaryObj n A e) (1 : ℕ))
      (y := gammaBase A e (1 : ℕ)) rfl (zeroIndex 1))
  refine ⟨(g.app (op (zeroIndex 1))).app (op ⦋0⦌) (l.app (op ⦋0⦌) q), ?_⟩
  have h3 : (iteratedLooping.toCell n (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))
      (zeroIndex 1)).app (op ⦋0⦌) ((g.app (op (zeroIndex 1))).app (op ⦋0⦌) (l.app (op ⦋0⦌) q)) =
      ULift.up p :=
    h2.trans (congrArg (((emptyBoundaryIncl n A).app (1 : ℕ)).app
      (op (loopIndex n (zeroIndex 1))) |>.app (op ⦋0⦌)) h1)
  exact (congrArg ULift.down h3).symm ▸ hp

end HigherBord

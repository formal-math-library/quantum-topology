import Canon.Lemmas.ComplementaryLemmas.Isotopy.ConstantMaps
import Canon.Lemmas.ComplementaryLemmas.Isotopy.Curves
import Canon.Lemmas.ComplementaryLemmas.Isotopy.PlaneFamily

/-!
# The smooth set of self-embeddings of the plane has no cofibrant replacement with an action

The families of self-embeddings of the plane act on the smooth set of these families. A smooth
simplicial set with such an action that maps to this smooth set, compatibly with the actions and by
a weak equivalence, is not cofibrant (`not_cofibrant_of_action`).

The reason: a vertex of the smooth simplicial set over the point can be moved by the shears of the
plane. So it lies in families of vertices of any dimension, and these are connected by smooth curves
in one larger family of shears (`exists_height`), which no cofibrant smooth simplicial set admits
(`SmoothCell.not_cofibrant_of_curves`).
-/

open CategoryTheory Opposite Simplicial Limits StructuredManifoldSite
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PlaneFamily

open SmoothCell

/-! ### Cartesian spaces as parameter spaces -/

/-- A cartesian space as a manifold. -/
abbrev space (j : manSite.CartesianEmbedding) (L : CartesianSpace) : SmallSmoothManifoldCat :=
  j.obj L

/-- A map of cartesian spaces as a map of manifolds. -/
abbrev spaceMap (j : manSite.CartesianEmbedding) {L L' : CartesianSpace} (a : L ⟶ L') :
    space j L ⟶ space j L' :=
  j.map a

/-- The manifold of a cartesian space is diffeomorphic to it. -/
def chart (j : manSite.CartesianEmbedding) (L : CartesianSpace) :
    Diffeomorph (𝓡 (space j L).dim) (𝓡 L.dim) (space j L) L.carrier ∞ :=
  j.diffeo L

variable {j : manSite.CartesianEmbedding}

theorem chart_map {L L' : CartesianSpace} (a : L ⟶ L') (m : space j L) :
    chart j L' (spaceMap j a m) = a (chart j L m) :=
  j.diffeo_map a m

theorem map_chart_symm {L L' : CartesianSpace} (a : L ⟶ L') (l : L.carrier) :
    spaceMap j a ((chart j L).symm l) = (chart j L').symm (a l) := by
  have h := chart_map (j := j) a ((chart j L).symm l)
  rw [(chart j L).apply_symm_apply] at h
  rw [← h, (chart j L').symm_apply_apply]

variable (j) in
/-- The functions that a family of maps of the plane gives: one of the coordinates of the image of
the point `(i, 0)`, for every natural number `i`. -/
def coordinates (d : ℕ → Fin 2) :
    j.toFunctor.op ⋙ FEmb.barHom planeOverPoint planeOverPoint ⟶ sequences where
  app L := ↾fun φ i => ⟨fun l => planeCoord (d i) (track (M := space j L.unop) φ (planePoint i 0)
    ((chart j L.unop).symm l)), (contMDiff_planeCoord (d i)).comp
      ((track (M := space j L.unop) φ (planePoint i 0)).contMDiff.comp
        (chart j L.unop).symm.contMDiff)⟩
  naturality L L' a := by
    refine ConcreteCategory.hom_ext _ _ fun φ => funext fun i => ContMDiffMap.ext fun l => ?_
    refine (congrArg (fun t : space j L'.unop ⟶ planeMan => planeCoord (d i)
      (t ((chart j L'.unop).symm l))) (track_pullback (M := space j L.unop) φ
        (spaceMap j a.unop) (planePoint i 0))).trans ?_
    exact congrArg (fun m => planeCoord (d i) (track (M := space j L.unop) φ (planePoint i 0) m))
      (map_chart_symm a.unop l)

/-! ### Shears with given heights -/

/-- The smooth functions on the product of a cartesian space with the line: each of them gives a
family of shears. -/
abbrev Height (j : manSite.CartesianEmbedding) (L : CartesianSpace) : Type :=
  C^∞⟮(𝓡 (space j L).dim).prod 𝓘(ℝ, ℝ), space j L × ℝ; 𝓘(ℝ, ℝ), ℝ⟯

variable (j) in
/-- A family of shears with `k` parameters that moves the points `(0, 0), …, (k - 1, 0)` by these
parameters. -/
theorem exists_height_apply (k : ℕ) : ∃ F : Height j (ExtendedSimplex.cartesianSpace k),
    ∀ m (i : Fin k), F (m, (i : ℕ)) = (chart j _ m).1 i := by
  obtain ⟨H, hH, hHi⟩ := exists_contDiff_interpolation (V := EuclideanSpace ℝ (Fin k)) (F := ℝ)
    (fun i x => if h : i < k then x ⟨i, h⟩ else 0) fun i => by
      split_ifs with h
      · exact (EuclideanSpace.proj (⟨i, h⟩ : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff
      · exact contDiff_const
  exact ⟨⟨fun p => H (p.2, (chart j _ p.1).1), hH.contMDiff.comp
    (contMDiff_snd.prodMk_space (contMDiff_subtype_val.comp
      ((chart j _).contMDiff.comp contMDiff_fst)))⟩, fun m i => (hHi i _).trans (dif_pos i.2)⟩

/-- Countably many families of shears over the line are restrictions of one family over the
plane. -/
theorem exists_height (g : ℕ → Height j realLine) :
    ∃ (G : Height j (ExtendedSimplex.cartesianSpace 2))
      (h : ℕ → (realLine ⟶ ExtendedSimplex.cartesianSpace 2)),
      ∀ k m t, G (spaceMap j (h k) m, t) = g k (m, t) := by
  let a (s : ℝ) : space j realLine :=
    (chart j realLine).symm (euclideanPoint 1 (EuclideanSpace.single 0 s))
  have ha (m : space j realLine) : a ((chart j realLine m).1 0) = m := by
    refine (congrArg (chart j realLine).symm (Subtype.ext (PiLp.ext fun i => ?_))).trans
      ((chart j realLine).symm_apply_apply m)
    rw [Subsingleton.elim i 0]
    exact (PiLp.single_apply _ _ _ _ _).trans (if_pos rfl)
  have hg (k : ℕ) : ContDiff ℝ ∞ fun v : ℝ × ℝ => g k (a v.1, v.2) := by
    have h₁ : ContDiff ℝ ∞ fun v : ℝ × ℝ =>
        (EuclideanSpace.single 0 v.1 : EuclideanSpace ℝ (Fin 1)) :=
      contDiff_euclidean.2 fun i => by
        simp only [PiLp.single_apply]
        split_ifs
        · exact contDiff_fst
        · exact contDiff_const
    exact ((g k).contMDiff.comp (((chart j realLine).symm.contMDiff.comp
      ((contMDiff_euclideanPoint 1).comp h₁.contMDiff)).prodMk contDiff_snd.contMDiff)).contDiff
  obtain ⟨G, hG, hGk⟩ := exists_contDiff_interpolation _ hg
  have h₁ (i : Fin 2) : ContMDiff
      ((𝓡 (space j (ExtendedSimplex.cartesianSpace 2)).dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : space j (ExtendedSimplex.cartesianSpace 2) × ℝ => (chart j _ p.1).1 i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.comp
      (contMDiff_subtype_val.comp ((chart j _).contMDiff.comp contMDiff_fst))
  have h₂ (k : ℕ) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) =>
      (WithLp.toLp 2 ![(k : ℝ), x 0] : EuclideanSpace ℝ (Fin 2)) :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact contDiff_const
      · exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  refine ⟨⟨fun p => G ((chart j _ p.1).1 0, ((chart j _ p.1).1 1, p.2)),
    hG.contMDiff.comp ((h₁ 0).prodMk_space ((h₁ 1).prodMk_space contMDiff_snd))⟩,
    fun k => (⟨fun l => euclideanPoint 2 (WithLp.toLp 2 ![(k : ℝ), l.1 0]),
      (contMDiff_euclideanPoint 2).comp ((h₂ k).contMDiff.comp contMDiff_subtype_val)⟩ :
        C^∞⟮𝓡 1, realLine.carrier; 𝓡 2, (ExtendedSimplex.cartesianSpace 2).carrier⟯),
    fun k m t => ?_⟩
  refine Eq.trans ?_ ((hGk k ((chart j realLine m).1 0, t)).trans (congrArg (fun z => g k (z, t))
    (ha m)))
  refine congrArg (fun l : (ExtendedSimplex.cartesianSpace 2).carrier => G (l.1 0, (l.1 1, t)))
    (chart_map _ m)

/-! ### Smooth simplicial sets on which the shears act -/

/-- The point as a cartesian space. -/
abbrev origin : CartesianSpace :=
  ExtendedSimplex.cartesianSpace 0

instance : Subsingleton (space j origin) :=
  have : Subsingleton origin.carrier :=
    ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)⟩
  (chart j origin).injective.subsingleton

/-- Let the shears move the vertices of a smooth simplicial set that maps to the self-embeddings of
the plane, compatibly with these moves. If it has a vertex over the point, it is not cofibrant. -/
theorem not_cofibrant_of_vertex {K : SmoothSSet.{0}}
    (move : ∀ {L : CartesianSpace}, Height j L → (vertices.obj K).obj (op L) →
      (vertices.obj K).obj (op L))
    (map_move : ∀ {L L' : CartesianSpace} (a : L' ⟶ L) {g : Height j L} {g' : Height j L'},
      (∀ m t, g (spaceMap j a m, t) = g' (m, t)) → ∀ x,
        (vertices.obj K).map a.op (move g x) = move g' ((vertices.obj K).map a.op x))
    (q : vertices.obj K ⟶ j.toFunctor.op ⋙ FEmb.barHom planeOverPoint planeOverPoint)
    (hq : ∀ {L : CartesianSpace} (g : Height j L) x,
      q.app (op L) (move g x) = FEmb.BarPoint.comp (shear g) (q.app (op L) x))
    (x : (vertices.obj K).obj (op origin)) : ¬ SmoothSSet.cofibrations (initial.to K) := by
  let m₀ : space j origin := (chart j origin).symm ⟨0, trivial⟩
  let image {L : CartesianSpace} (a : (vertices.obj K).obj (op L)) : Family (space j L) :=
    q.app (op L) a
  choose d y hy using fun i : ℕ => exists_deriv_ne_zero (slice_injective (image x) m₀) i
  let f (i : ℕ) (t : ℝ) : ℝ := planeCoord (d i) (slice (image x) m₀ (planePoint i t))
  let base (L : CartesianSpace) : (vertices.obj K).obj (op L) :=
    (vertices.obj K).map (toOrigin L).op x
  have hbase {L L' : CartesianSpace} (h : L' ⟶ L) :
      (vertices.obj K).map h.op (base L) = base L' :=
    (Functor.map_comp_apply (vertices.obj K) (toOrigin L).op h.op x).symm.trans
      (congrArg (fun k => (vertices.obj K).map k.op x) (eq_toOrigin (h ≫ toOrigin L)))
  have he {L : CartesianSpace} (g : Height j L) (i : ℕ) (l : L.carrier) :
      ((q ≫ coordinates j d).app (op L) (move g (base L)) :
        ℕ → C^∞⟮𝓡 L.dim, L.carrier; 𝓘(ℝ), ℝ⟯) i l = f i (g ((chart j L).symm l, i)) := by
    change planeCoord (d i) (track (image (move g (base L))) (planePoint i 0)
      ((chart j L).symm l)) = _
    have h₁ : image (move g (base L)) = FEmb.BarPoint.comp (shear g) (image (base L)) := hq g _
    have h₂ : image (base L) = (image x).pullback (spaceMap j (toOrigin L)) :=
      NatTrans.naturality_apply q (toOrigin L).op x
    rw [h₁, track_comp, track_shear, zero_add, h₂, slice_pullback,
      Subsingleton.elim (spaceMap j (toOrigin L) ((chart j L).symm l)) m₀]
  choose F hF using exists_height_apply j
  refine not_cofibrant_of_curves (q ≫ coordinates j d) ExtendedSimplex.cartesianSpace
    (fun k => move (F k) (base _)) (fun k => ?_) fun γ => ?_
  · refine hasRank_of_deriv_ne_zero (f := f) (y := y) (fun i l => ?_) hy
    refine (he (F k) i l).trans (congrArg (f i) ((hF k _ i).trans ?_))
    rw [(chart j _).apply_symm_apply]
  · let g (k : ℕ) : Height j realLine := ⟨fun p => F k (spaceMap j (γ k) p.1, p.2),
      (F k).contMDiff.comp (((spaceMap j (γ k)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)⟩
    obtain ⟨G, h, hG⟩ := exists_height g
    refine ⟨_, move G (base _), h, fun k => ?_⟩
    rw [map_move (h k) (hG k), map_move (g' := g k) (γ k) fun _ _ => rfl, hbase, hbase]

/-- If the target of a weak equivalence has a vertex over the point, then so has its source. -/
theorem nonempty_of_weakEquivalences {K K' : SmoothSSet.{0}} {e : K ⟶ K'}
    (he : SmoothSSet.weakEquivalences e) (x : (vertices.obj K').obj (op origin)) :
    Nonempty ((vertices.obj K).obj (op origin)) := by
  by_contra hK
  have hK' (L : CartesianSpaceᵒᵖ) (n : SimplexCategoryᵒᵖ) (y : (K.obj L).obj n) : False :=
    hK ⟨(K.obj _).map (SimplexCategory.const ⦋0⦌ n.unop 0).op ((K.map (pointOf L.unop).op).app n y)⟩
  obtain ⟨ψ, -⟩ := (bijective_comp_constantSmooth he PEmpty).2
    { app L :=
        { app n := ↾fun y => (hK' L n y).elim
          naturality n _ _ := by ext y; exact (hK' L n y).elim }
      naturality L _ _ := by ext n y; exact (hK' L n y).elim }
  exact PEmpty.elim ((ψ.app (op origin)).app (op ⦋0⦌) x)

/-- Let the families of self-embeddings of the plane act on a smooth simplicial set `K`, naturally
in the parameter space. If `K` maps to the smooth set of these families by a weak equivalence that
is compatible with the actions, then `K` is not cofibrant. -/
theorem not_cofibrant_of_action {K : SmoothSSet.{0}}
    (act : ∀ {L : CartesianSpace}, FEmb.BarPoint planeOverPoint planeOverPoint (j.obj L) →
      (K.obj (op L) ⟶ K.obj (op L)))
    (act_restrict : ∀ {L L' : CartesianSpace} (a : L' ⟶ L)
      (φ : FEmb.BarPoint planeOverPoint planeOverPoint (j.obj L)),
      K.map a.op ≫ act (φ.restrict (j.map a)) = act φ ≫ K.map a.op)
    (e : K ⟶ j.toFunctor.op ⋙ FEmb.barHom planeOverPoint planeOverPoint ⋙
      Functor.const SimplexCategoryᵒᵖ)
    (comm : ∀ {L : CartesianSpace} (φ : FEmb.BarPoint planeOverPoint planeOverPoint (j.obj L)),
      act φ ≫ e.app (op L) =
        e.app (op L) ≫ (Functor.const SimplexCategoryᵒᵖ).map (↾fun ψ => φ.comp ψ))
    (he : SmoothSSet.weakEquivalences e) : ¬ SmoothSSet.cofibrations (initial.to K) := by
  obtain ⟨x⟩ := nonempty_of_weakEquivalences he (FEmb.BarPoint.id planeOverPoint (j.obj origin))
  refine not_cofibrant_of_vertex (j := j)
    (fun {L} g x => (act (L := L) (shear g)).app (op ⦋0⦌) x) (fun {L L'} a {g g'} h x => ?_)
    (vertices.map e) (fun {L} g x => ?_) x
  · refine (ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f (op ⦋0⦌))
      (act_restrict a (shear g))) x).symm.trans ?_
    exact congrArg (fun φ => (act (L := L') φ).app (op ⦋0⦌) ((vertices.obj K).map a.op x))
      (shear_pullback h)
  · exact ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f (op ⦋0⦌))
      (comm (L := L) (shear g))) x

end ComplementaryLemmas.PlaneFamily

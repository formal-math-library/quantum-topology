import Canon.InfinityCat.CutPullback
import Canon.InfinityCat.DeltaOfSymmetric.Sanity

/-!
# Tests: the pullback along the cut functor, with its projection

Tests of `InfinityCat.IsCutPullback`.

* Existence and uniqueness: the chosen pullback, with its first projection, is one; any two
  are related by an isomorphism compatible with the maps to the base and with the projections;
  the notion is invariant under isomorphisms.
* The link with `InfinityCat.IsDeltaOfSymmetric`: a map comes from `q` exactly when some map
  exhibits it as the pullback of `q` along the cut functor.
* What the projection does: it lies over the cut functor, and the objects over `I` correspond,
  by the projection, to the objects of `q` over the pointed set of the cells of `I`; for a
  symmetric monoidal infinity-category the result has `n` compatible tensor products, and the
  projection carries coCartesian lifts to coCartesian edges of `q`.
* Examples: the truth values with `n` compatible tensor products, with the projection of the
  chosen pullback; for the identity of the nerve of pointed finite sets and the identity of
  the nerve of the opposite of `Δⁿ`, the only projection is the nerve of the cut functor.
* Failing examples: there the constant map at `⟨1⟩` is not a projection, since the object
  `[0]` of `Δ¹` has no cell; a commutative square that is not a pullback, with the empty
  simplicial set as its corner, is not one.
-/

namespace InfinityCat

namespace CutPullbackSanity

universe u

open CategoryTheory SSet Simplicial Opposite Limits

variable {n : ℕ} {C C' V : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-! ### Existence, uniqueness, invariance -/

/-- The chosen pullback of a map to the nerve of pointed finite sets along the cut functor,
with its first projection, is a pullback along the cut functor. -/
theorem isCutPullback_pullback (q : V ⟶ NFin.{u}) (n : ℕ) :
    IsCutPullback q (pullback.snd q (NDelta.cut.{u} n)) (pullback.fst q (NDelta.cut.{u} n)) :=
  IsPullback.of_hasPullback _ _

/-- A map to the nerve of the opposite of `Δⁿ` comes from `q` exactly when some map to the
source of `q` exhibits it as the pullback of `q` along the cut functor. -/
theorem isDeltaOfSymmetric_iff_exists_isCutPullback (q : V ⟶ NFin.{u}) (p : C ⟶ NDelta.{u} n) :
    IsDeltaOfSymmetric q p ↔ ∃ t : C ⟶ V, IsCutPullback q p t :=
  Iff.rfl

/-- Two pullbacks of the same map along the cut functor are related by an isomorphism that is
compatible with the maps to the base and with the projections. -/
theorem exists_iso_of_isCutPullback {p' : C' ⟶ NDelta.{u} n} {t' : C' ⟶ V}
    (h : IsCutPullback q p t) (h' : IsCutPullback q p' t') :
    ∃ e : C ≅ C', e.hom ≫ p' = p ∧ e.hom ≫ t' = t :=
  ⟨h.isoIsPullback _ _ h', h.isoIsPullback_hom_snd _ _ h', h.isoIsPullback_hom_fst _ _ h'⟩

/-- A map of simplicial sets to a pullback along the cut functor is determined by its
composites with the map to the base and with the projection. -/
theorem hom_ext_of_isCutPullback (h : IsCutPullback q p t) {X : SSet.{u}} {a b : X ⟶ C}
    (hp : a ≫ p = b ≫ p) (ht : a ≫ t = b ≫ t) : a = b :=
  h.hom_ext ht hp

/-- The notion is invariant under isomorphisms of the corner. -/
theorem isCutPullback_iso_comp (h : IsCutPullback q p t) (e : C' ≅ C) :
    IsCutPullback q (e.hom ≫ p) (e.hom ≫ t) :=
  IsPullback.of_iso h e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (by simp) (by simp)

/-! ### What the projection does -/

/-- The projection lies over the nerve of the cut functor. -/
theorem comp_eq_of_isCutPullback (h : IsCutPullback q p t) : t ≫ q = p ≫ NDelta.cut.{u} n :=
  h.w

/-- The projection sends an object over `I` to an object of `q` over the pointed set
`{*, 1, …, i₁ ⋯ iₙ}` of the cells of `I`. -/
theorem app_app_of_isCutPullback (h : IsCutPullback q p t) (I : Fin n → SimplexCategory)
    (a : C _⦋0⦌) (ha : p.app _ a = NDelta.pt I) :
    q.app _ (t.app _ a) = NFin.pt (DeltaN.numCells I) := by
  have hw : q.app _ (t.app _ a) = (NDelta.cut.{u} n).app _ (p.app _ a) :=
    congrArg (fun φ => φ.app _ a) h.w
  rw [hw, ha, NDelta.cut_pt]

/-- The objects over `I` are the objects of `q` over the pointed set of the cells of `I`:
every such object of `q` is the image under the projection of exactly one object over `I`. -/
theorem existsUnique_vertex_of_isCutPullback (h : IsCutPullback q p t)
    (I : Fin n → SimplexCategory) (x : V _⦋0⦌) (hx : q.app _ x = NFin.pt (DeltaN.numCells I)) :
    ∃! a : C _⦋0⦌, t.app _ a = x ∧ p.app _ a = NDelta.pt I := by
  obtain ⟨a, ha, hp⟩ := exists_app_of_isPullback h x (NDelta.pt I)
    (by rw [hx, NDelta.cut_pt])
  exact ⟨a, ⟨ha, hp⟩, fun b hb => app_ext_of_isPullback h (hb.1.trans ha.symm)
    (hb.2.trans hp.symm)⟩

/-- For a symmetric monoidal infinity-category `q`, a pullback of `q` along the cut functor
is an infinity-category with `n` compatible tensor products. -/
theorem isDeltaMonoidal_of_isCutPullback (hq : IsSymmetricMonoidal q)
    (h : IsCutPullback q p t) : IsDeltaMonoidal n p :=
  isDeltaMonoidal_of_isPullback_cut h hq

/-- The tensor products are computed in `q`: over every edge of the base, from every object,
there is a coCartesian edge that the projection sends to a coCartesian edge of `q`. -/
theorem exists_isCoCartesianEdge_app_of_isCutPullback (h : IsCutPullback q p t)
    (hq : IsCoCartesianFibration q) (x : C _⦋0⦌) (f : (NDelta.{u} n) _⦋1⦌)
    (hf : (NDelta.{u} n).δ 1 f = p.app _ x) :
    ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ p.app _ e = f ∧ IsCoCartesianEdge p e ∧
      IsCoCartesianEdge q (t.app _ e) :=
  DeltaOfSymmetricSanity.exists_isCoCartesianEdge_app h hq x f hf

/-! ### Examples -/

/-- The truth values with `n` compatible tensor products, with the projection of the chosen
pullback to the symmetric monoidal infinity-category of truth values. -/
theorem isCutPullback_truthProj (n : ℕ) :
    IsCutPullback PropFam.proj.{u} (DeltaOfSymmetricSanity.truthProj.{u} n)
      (pullback.fst PropFam.proj.{u} (NDelta.cut.{u} n)) :=
  isCutPullback_pullback _ n

/-- For the identity of the nerve of pointed finite sets and the identity of the nerve of the
opposite of `Δⁿ`, the projection is the nerve of the cut functor, and no other map. -/
theorem isCutPullback_id_id_iff (n : ℕ) (t : NDelta.{u} n ⟶ NFin.{u}) :
    IsCutPullback (𝟙 NFin.{u}) (𝟙 (NDelta.{u} n)) t ↔ t = NDelta.cut.{u} n := by
  constructor
  · intro h
    have := h.w
    rwa [Category.comp_id, Category.id_comp] at this
  · rintro rfl
    exact IsPullback.of_vert_isIso ⟨by simp⟩

/-! ### Failing examples -/

/-- The constant map at `⟨1⟩` is not the projection for the identities, for one tensor
product: the object `[0]` of `Δ¹` has no cell, so that the cut functor sends it to `⟨0⟩`. -/
theorem not_isCutPullback_id_id_const :
    ¬ IsCutPullback (𝟙 NFin.{u}) (𝟙 (NDelta.{u} 1)) (SSet.const (NFin.pt 1)) := by
  intro h
  have h1 := congrArg (fun φ : NDelta.{u} 1 ⟶ NFin.{u} => φ.app _ (NDelta.pt fun _ => ⦋0⦌))
    ((isCutPullback_id_id_iff 1 _).1 h)
  have h2 : NFin.pt.{u} 1 = NFin.pt (DeltaN.numCells fun _ : Fin 1 => ⦋0⦌) :=
    h1.trans (NDelta.cut_pt _)
  have h3 : (1 : ℕ) = DeltaN.numCells fun _ : Fin 1 => ⦋0⦌ :=
    congrArg ULift.down ((nerveEquiv (C := FinPtd.{u})).symm.injective h2)
  simp [DeltaN.numCells] at h3

/-- A commutative square that is not a pullback: the empty simplicial set, with its maps to
the nerve of the opposite of `Δⁿ` and to the nerve of pointed finite sets, is not a pullback
of the identity along the cut functor. -/
theorem not_isCutPullback_id_bot (n : ℕ) :
    ¬ IsCutPullback (𝟙 NFin.{u}) (⊥ : (NDelta.{u} n).Subcomplex).ι
      ((⊥ : (NDelta.{u} n).Subcomplex).ι ≫ NDelta.cut.{u} n) := by
  intro h
  obtain ⟨a, -, -⟩ := existsUnique_vertex_of_isCutPullback h (fun _ => ⦋1⦌)
    (NFin.pt (DeltaN.numCells fun _ : Fin n => ⦋1⦌)) rfl
  exact a.2.elim

end CutPullbackSanity

end InfinityCat

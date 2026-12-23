import Canon.Clasper.StringLinkFiltration
import Canon.Clasper.CMove.Sanity
import Canon.Clasper.PureBraidsOne.Sanity
import Canon.Clasper.StringLinkMonoid.Sanity
import Canon.Lemmas.Clasper.ArcWinding
import Canon.Lemmas.Clasper.ClaspStringLink
import Canon.Lemmas.Clasper.StringLinkLoop
import Canon.Lemmas.Clasper.VerticalSurgery
import Canon.Surface.Torus

/-!
# Tests for `Clasper.StringLinkClass.cFiltration`

The submonoid `L_k(S, n)` of the string links that are `C_k`-equivalent to the trivial one, in
the monoid of string links in a thickened surface.

* Closure under stacking, and congruence: a move on either factor is a move on the product, and
  a factor of `L_k` on the right can be cancelled.
* Moves: surgery on a simple strict tree clasper of degree `k` from the trivial string link gives
  a member; every result of such a surgery is again in vertical position, so that every simple
  `C_k`-move of links on a string link in vertical position gives a move of classes, and each
  move of classes is a simple `C_k`-move of the links of two representatives.
* For `k = 0` the submonoid is trivial; without strands it is the whole monoid.
* Examples: on every surface without boundary a member of `L_1` obtained by a move; in the
  thickened plane the clasp of two vertical strands lies in `L_1` and is not the unit, the
  linking integral of the two strands being changed, so that `L_1` differs from `L_0`.
* The strands of a member do not wind with respect to a map of the surface to the circle.  So in
  the thickened torus, a closed oriented surface, the strand that turns once around a circle is
  in no `L_k`, and every `L_k` lies in the submonoid of the string links that are homotopic to
  the trivial one.
-/

namespace Clasper

namespace StringLinkClass

open VerticalStringLink Link
open scoped Manifold ContDiff

/-- The torus is a surface. -/
theorem fact_finrank_torus :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin]⟩

/-- The plane is a surface. -/
theorem fact_finrank_plane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The coordinate plane `ℂ` is a surface. -/
theorem fact_finrank_complex : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

attribute [local instance] fact_finrank_torus fact_finrank_plane fact_finrank_complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}
  (o : Manifold.Orientation I S) (x : Fin n ↪ I.interior S)

/-! ### Moves of classes -/

/-- Surgery on a simple strict tree clasper of degree `k` between string links in vertical
position is a move of their classes. -/
theorem isSimpleCStep_of_isSurgery {k : ℕ} {γ γ' : VerticalStringLink I x}
    {T : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ.toStringLink.carrier}
    (ht : T.IsTree) (hst : T.IsStrict) (hsi : T.IsSimple) (hk : T.degree = k)
    (hs : γ.toStringLink.IsSurgery T γ'.toStringLink) : IsSimpleCStep o k (mk γ) (mk γ') :=
  ⟨γ, γ', T, rfl, rfl, ht, hst, hsi, hk, hs⟩

/-- A move of classes is a simple `C_k`-move, and so a simple `C_k`-equivalence, of the links of
some string links of the two classes. -/
theorem exists_isSimpleCMove_of_isSimpleCStep {k : ℕ} {a b : StringLinkClass I x}
    (h : IsSimpleCStep o k a b) : ∃ γ γ' : VerticalStringLink I x, mk γ = a ∧ mk γ' = b ∧
      γ.toStringLink.IsSimpleCMove (o.prod (Manifold.Orientation.icc 0 1)) k γ'.toStringLink ∧
      γ.toStringLink.SimpleCEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k
        γ'.toStringLink := by
  obtain ⟨γ, γ', T, ha, hb, ht, hst, hsi, hk, hs⟩ := h
  have hm : γ.toStringLink.IsSimpleCMove (o.prod (Manifold.Orientation.icc 0 1)) k
      γ'.toStringLink := ⟨T, γ'.toStringLink, ht, hst, hsi, hk, hs, Link.Equivalent.refl _⟩
  exact ⟨γ, γ', ha, hb, hm, hm.simpleCEquivalent⟩

/-- Every simple `C_k`-move of links that starts at the link of a string link in vertical position
gives a move of classes, to a string link whose link is equivalent to the end of the move. -/
theorem exists_isSimpleCStep_of_isSimpleCMove {k : ℕ} {γ : VerticalStringLink I x}
    {η : StringLink I fun i => (x i : S)}
    (h : γ.toStringLink.IsSimpleCMove (o.prod (Manifold.Orientation.icc 0 1)) k η) :
    ∃ γ' : VerticalStringLink I x,
      IsSimpleCStep o k (mk γ) (mk γ') ∧ γ'.toStringLink.Equivalent η := by
  obtain ⟨T, η₁, ht, hst, hsi, hk, ⟨f, hf, harc, -⟩, he⟩ := h
  obtain ⟨γ', hs, harc'⟩ := γ.exists_isSurgery_of_isSurgeryMap hf
  refine ⟨γ', isSimpleCStep_of_isSurgery o x ht hst hsi hk hs, ?_⟩
  rwa [show γ'.toStringLink = η₁ from
    Link.ext (fun i t => (harc' i t).trans (harc i t).symm) fun j => j.elim0]

/-- A move on the right factor of a product is a move on the product. -/
theorem isSimpleCStep_mul_left {k : ℕ} {a a' : StringLinkClass I x} (h : IsSimpleCStep o k a a')
    (c : StringLinkClass I x) : IsSimpleCStep o k (c * a) (c * a') := by
  obtain ⟨γ, γ', T, rfl, rfl, ht, hst, hsi, hk, hs⟩ := h
  obtain ⟨δ, rfl⟩ := exists_mk_eq c
  obtain ⟨T', ⟨ht', hst', hsi'⟩, hn, hs'⟩ := δ.exists_isSurgery_stack_upper hs
  exact ⟨_, _, T', rfl, rfl, ht' ht, hst' hst, hsi' hsi, (congrArg (· + 1) hn).trans hk, hs'⟩

/-- For `k = 0` there is no move. -/
theorem not_isSimpleCStep_zero (a b : StringLinkClass I x) : ¬ IsSimpleCStep o 0 a b :=
  fun ⟨_, _, _, _, _, _, _, _, h, _⟩ => Nat.succ_ne_zero _ h

variable [Fact (Module.finrank ℝ E = 2)]

/-! ### The submonoid -/

/-- The class of the trivial string link lies in `L_k(S, n)`. -/
theorem mk_trivial_mem_cFiltration (k : ℕ) : mk (trivial x) ∈ cFiltration o x k :=
  (cFiltration o x k).one_mem

/-- The stack of two string links with classes in `L_k(S, n)` has its class in `L_k(S, n)`. -/
theorem mk_stack_mem_cFiltration {k : ℕ} {γ γ' : VerticalStringLink I x}
    (h : mk γ ∈ cFiltration o x k) (h' : mk γ' ∈ cFiltration o x k) :
    mk (stack (1 / 2) one_half_pos one_half_lt_one γ γ') ∈ cFiltration o x k :=
  (cFiltration o x k).mul_mem h h'

/-- A factor of `L_k(S, n)` on the right can be cancelled: `a b` is joined to `a` by moves on the
second factor. -/
theorem mem_cFiltration_of_mul_mem {k : ℕ} {a b : StringLinkClass I x}
    (hab : a * b ∈ cFiltration o x k) (hb : b ∈ cFiltration o x k) :
    a ∈ cFiltration o x k := by
  have key : ∀ {c c' : StringLinkClass I x}, Relation.EqvGen (IsSimpleCStep o k) c c' →
      Relation.EqvGen (IsSimpleCStep o k) (a * c) (a * c') := by
    intro c c' h
    induction h with
    | rel _ _ h => exact .rel _ _ (isSimpleCStep_mul_left o x h a)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have h := key hb
  rw [mul_one] at h
  exact .trans _ _ _ (.symm _ _ h) hab

/-- The two ends of a surgery on a simple strict tree clasper of degree `k` lie in `L_k(S, n)`
together. -/
theorem mk_mem_cFiltration_iff_of_isSurgery {k : ℕ} {γ γ' : VerticalStringLink I x}
    {T : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ.toStringLink.carrier}
    (ht : T.IsTree) (hst : T.IsStrict) (hsi : T.IsSimple) (hk : T.degree = k)
    (hs : γ.toStringLink.IsSurgery T γ'.toStringLink) :
    mk γ ∈ cFiltration o x k ↔ mk γ' ∈ cFiltration o x k :=
  ⟨fun h => .trans _ _ _ (.symm _ _ (.rel _ _ (isSimpleCStep_of_isSurgery o x ht hst hsi hk hs)))
      h,
    fun h => .trans _ _ _ (.rel _ _ (isSimpleCStep_of_isSurgery o x ht hst hsi hk hs)) h⟩

/-- A string link obtained from the trivial one by surgery on a simple strict tree clasper of
degree `k` has its class in `L_k(S, n)`. -/
theorem mk_mem_cFiltration_of_isSurgery_trivial {k : ℕ} {γ : VerticalStringLink I x}
    {T : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) (trivial x).toStringLink.carrier}
    (ht : T.IsTree) (hst : T.IsStrict) (hsi : T.IsSimple) (hk : T.degree = k)
    (hs : (trivial x).toStringLink.IsSurgery T γ.toStringLink) : mk γ ∈ cFiltration o x k :=
  (mk_mem_cFiltration_iff_of_isSurgery o x ht hst hsi hk hs).1 (mk_trivial_mem_cFiltration o x k)

/-- For `k = 0` there are no moves and `L_0(S, n)` consists of the unit alone. -/
theorem mem_cFiltration_zero_iff {a : StringLinkClass I x} : a ∈ cFiltration o x 0 ↔ a = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ (cFiltration o x 0).one_mem⟩
  change Relation.EqvGen (IsSimpleCStep o 0) a 1 at h
  generalize (1 : StringLinkClass I x) = b at h ⊢
  induction h with
  | rel _ _ h => exact absurd h (not_isSimpleCStep_zero o x _ _)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- In particular, over two points of the plane `L_0` is trivial, in contrast with `L_1`. -/
theorem cFiltration_zero_eq_bot_plane
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (x : Fin 2 ↪ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2))) : cFiltration o x 0 = ⊥ :=
  (Submonoid.eq_bot_iff_forall _).2 fun _ h => (mem_cFiltration_zero_iff o x).1 h

/-- Without strands there is one string link, so one class, and `L_k(S, 0)` is the whole
monoid. -/
theorem cFiltration_eq_top_of_isEmpty (x : Fin 0 ↪ I.interior S) (k : ℕ) :
    cFiltration o x k = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨γ, rfl⟩ := exists_mk_eq a
  have hγ : γ = trivial x := VerticalStringLink.ext (fun i => i.elim0) fun i => i.elim0
  rw [hγ]
  exact mk_trivial_mem_cFiltration o x k

/-! ### The winding of the strands -/

omit [Fact (Module.finrank ℝ E = 2)] in
/-- Classes joined by moves wind equally along each strand with respect to a map of the surface
to the circle. -/
theorem angle_sub_eq_of_eqvGen {k : ℕ} {w : S → Circle} (hw : Continuous w) (i : Fin n)
    {a b : StringLinkClass I x} (h : Relation.EqvGen (IsSimpleCStep o k) a b) :
    ∀ γ γ' : VerticalStringLink I x, mk γ = a → mk γ' = b → ∀ β β' : ℝ → ℝ,
      Continuous β → Continuous β' →
      (∀ s : unitInterval, w (γ.strand i s) = Circle.exp (β s)) →
      (∀ s : unitInterval, w (γ'.strand i s) = Circle.exp (β' s)) →
      β 1 - β 0 = β' 1 - β' 0 := by
  induction h with
  | rel a b h =>
    intro γ γ' hγ hγ' β β' hβ hβ' hwγ hwγ'
    obtain ⟨δ, δ', hδ, hδ', -, hC⟩ := exists_isSimpleCMove_of_isSimpleCStep o x h
    exact VerticalStringLink.angle_sub_eq_of_simpleCEquivalent
      (mk_eq_mk_iff.1 (hδ.trans hγ.symm)) (mk_eq_mk_iff.1 (hδ'.trans hγ'.symm)) hC hw i hβ hβ'
      hwγ hwγ'
  | refl a =>
    intro γ γ' hγ hγ' β β' hβ hβ' hwγ hwγ'
    exact (mk_eq_mk_iff.1 (hγ.trans hγ'.symm)).angle_sub_eq hw i hβ hβ' hwγ hwγ'
  | symm a b _ ih =>
    intro γ γ' hγ hγ' β β' hβ hβ' hwγ hwγ'
    exact (ih γ' γ hγ' hγ β' β hβ' hβ hwγ' hwγ).symm
  | trans a b c _ _ ih ih' =>
    intro γ γ' hγ hγ' β β' hβ hβ' hwγ hwγ'
    obtain ⟨δ, hδ⟩ := exists_mk_eq b
    obtain ⟨β₀, hβ₀, hwδ⟩ := exists_angle_of_continuous
      (c := fun s : unitInterval => w (δ.strand i s))
      (hw.comp ((δ.contMDiff_strand i).continuous.comp continuous_subtype_val))
    exact (ih γ δ hγ hδ β β₀ hβ hβ₀ hwγ hwδ).trans
      (ih' δ γ' hδ hγ' β₀ β' hβ₀ hβ' hwδ hwγ')

/-- The strands of a string link of `L_k(S, n)` do not wind: a continuous angle of `w` along a
strand takes the same value at the two ends. -/
theorem angle_eq_of_mk_mem_cFiltration {k : ℕ} {γ₀ : VerticalStringLink I x}
    (h : mk γ₀ ∈ cFiltration o x k) {w : S → Circle} (hw : Continuous w) (i : Fin n)
    {β : ℝ → ℝ} (hβ : Continuous β)
    (hγ : ∀ s : unitInterval, w (γ₀.strand i s) = Circle.exp (β s)) : β 1 = β 0 := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (w (x i))
  have key := angle_sub_eq_of_eqvGen o x hw i h γ₀ (trivial x) rfl rfl β (fun _ => a) hβ
    continuous_const hγ (fun _ => ha.symm)
  linarith

/-- In the thickened punctured plane the strand of a member does not wind around the puncture,
although surgery on a clasper with a leaf around the puncture makes a vertical strand wind: the
moves use claspers without leaves. -/
theorem angle_eq_puncturedPlane
    (x : Fin 1 ↪ 𝓘(ℝ, ℂ).interior puncturedPlane) {k : ℕ} {γ : VerticalStringLink 𝓘(ℝ, ℂ) x}
    (h : mk γ ∈ cFiltration puncturedOrientation x k) {β : ℝ → ℝ} (hβ : Continuous β)
    (hγ : ∀ s : unitInterval, Jordan.dir (γ.strand 0 s : ℂ) = Circle.exp (β s)) : β 1 = β 0 :=
  angle_eq_of_mk_mem_cFiltration puncturedOrientation x h (w := fun p => Jordan.dir (p : ℂ))
    (Jordan.continuousOn_dir.comp_continuous continuous_subtype_val fun p => p.2) 0 hβ hγ

/-! ### Members obtained by moves -/

/-- On every oriented surface without boundary there are two points, one of them given, and a
string link over them in `L_1` obtained from the trivial one by a simple `C_1`-move. -/
theorem exists_isSimpleCStep_one_mem_cFiltration {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] {S : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
    (o : Manifold.Orientation 𝓘(ℝ, E) S) (x₀ : S) :
    ∃ (x : Fin 2 ↪ 𝓘(ℝ, E).interior S) (γ : VerticalStringLink 𝓘(ℝ, E) x),
      (x 0 : S) = x₀ ∧ IsSimpleCStep o 1 1 (mk γ) ∧ mk γ ∈ cFiltration o x 1 := by
  obtain ⟨e, hx, η, h0, hmove, -⟩ :=
    Link.exists_isSimpleCMove_trivialStringLink_surface Fact.out o x₀
  let x : Fin 2 ↪ 𝓘(ℝ, E).interior S :=
    ⟨fun i => ⟨e i, by rw [ModelWithCorners.interior_eq_univ]; exact Set.mem_univ _⟩,
      fun i j h => hx (congrArg Subtype.val h)⟩
  have he : (trivial x).toStringLink = trivialStringLink (I := 𝓘(ℝ, E)) e hx :=
    Link.ext (fun i t => toStringLink_trivial_arc x i t) fun j => j.elim0
  rw [← he] at hmove
  obtain ⟨γ, hγ, -⟩ := exists_isSimpleCStep_of_isSimpleCMove o x hmove
  exact ⟨x, γ, h0, hγ, .symm _ _ (.rel _ _ hγ)⟩

/-- Example: in the thickened plane the clasp of two vertical strands has its class in `L_1` and
is not isotopic to the trivial string link, so that `L_1` is larger than `L_0`. -/
theorem exists_mem_cFiltration_one_ne_one :
    ∃ (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      (x : Fin 2 ↪ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2))) (a : StringLinkClass (𝓡 2) x),
      a ∈ cFiltration o x 1 ∧ a ≠ 1 ∧ cFiltration o x 1 ≠ cFiltration o x 0 := by
  obtain ⟨o, x, γ, G, ht, hst, hsi, hk, hs, hne⟩ := exists_isSurgery_trivial_plane_not_isotopic
  have hmem := mk_mem_cFiltration_of_isSurgery_trivial o x ht hst hsi hk hs
  have h1 : mk γ ≠ 1 := fun h => hne (mk_eq_mk_iff.1 h)
  exact ⟨o, x, mk γ, hmem, h1, fun h => h1 ((mem_cFiltration_zero_iff o x).1 (h ▸ hmem))⟩

/-! ### The thickened torus -/

/-- Non-member, for every `k`, on a closed oriented surface: in the thickened torus the class of
the string link whose strand turns once around the first circle lies in no `L_k`.  The angle of
the first coordinate increases by `2π` along its strand. -/
theorem mk_aroundTorus_notMem_cFiltration
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) (k : ℕ) :
    mk (VerticalStringLink.aroundTorus x) ∉ cFiltration o x k := by
  intro h
  obtain ⟨a, ha⟩ := Circle.exp_surjective (x 0 : Circle × Circle).1
  have key := angle_eq_of_mk_mem_cFiltration o x h (w := Prod.fst) continuous_fst 0
    (β := fun t => a + 2 * Real.pi * TorusStrand.ramp t)
    (continuous_const.add (continuous_const.mul TorusStrand.contDiff_ramp.continuous))
    fun s => by
      show TorusStrand.turn (x 0 : Circle × Circle).1 s = _
      rw [← ha, TorusStrand.turn_exp]
  rw [TorusStrand.ramp_of_ge (by norm_num), TorusStrand.ramp_of_le (by norm_num)] at key
  linarith [Real.two_pi_pos]

/-- The same for the string link of the torus whose strand turns once around the first circle
while its height dips, which is not a pure braid when the dip is deep. -/
theorem mk_torus_notMem_cFiltration
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < 3 / 8) (k : ℕ) : mk (VerticalStringLink.torus x c hc0 hc) ∉ cFiltration o x k := by
  intro h
  obtain ⟨a, ha⟩ := Circle.exp_surjective (x 0 : Circle × Circle).1
  have key := angle_eq_of_mk_mem_cFiltration o x h (w := Prod.fst) continuous_fst 0
    (β := fun t => a + 2 * Real.pi * TorusStrand.ramp t)
    (continuous_const.add (continuous_const.mul TorusStrand.contDiff_ramp.continuous))
    fun s => by
      show TorusStrand.turn (x 0 : Circle × Circle).1 s = _
      rw [← ha, TorusStrand.turn_exp]
  rw [TorusStrand.ramp_of_ge (by norm_num), TorusStrand.ramp_of_le (by norm_num)] at key
  linarith [Real.two_pi_pos]

/-- On the torus every `L_k` is a proper submonoid of the monoid of string links with one
strand. -/
theorem cFiltration_ne_top_torus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) (k : ℕ) :
    cFiltration o x k ≠ ⊤ :=
  fun h => mk_aroundTorus_notMem_cFiltration o x k (h ▸ Submonoid.mem_top _)

/-- A loop in the circle with a continuous angle that returns to its value is trivial in the
fundamental group. -/
theorem _root_.Circle.fromPath_eq_one_of_angle {z : Circle} (c : Path z z) {β : ℝ → ℝ}
    (hβ : Continuous β) (hc : ∀ s : unitInterval, c s = Circle.exp (β s)) (h : β 1 = β 0) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) = 1 := by
  have key := (Circle.fundamentalGroupEquiv_apply_eq_iff c
    ⟨fun t : unitInterval => β t, hβ.comp continuous_subtype_val⟩ (fun t => (hc t).symm) 0).2
    (by simp [h])
  exact (Circle.fundamentalGroupEquiv z).injective (key.trans (map_one _).symm)

/-- On the torus the strands of a string link of `L_k` trace null-homotopic loops, for every
`k` and every number of strands: the two coordinates of a strand do not wind, and a loop of the
torus whose two coordinates are trivial is trivial. -/
theorem loopClass_eq_one_of_mem_cFiltration_torus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (x : Fin n ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) {k : ℕ}
    {a : StringLinkClass ((𝓡 1).prod (𝓡 1)) x} (ha : a ∈ cFiltration o x k) (i : Fin n) :
    loopClass i a = 1 := by
  obtain ⟨γ, rfl⟩ := exists_mk_eq a
  rw [loopClass_mk]
  have hpr : ∀ {w : Circle × Circle → Circle} (hw : Continuous w),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.loop i).map hw)) = 1 := by
    intro w hw
    obtain ⟨β, hβ, hβγ⟩ := exists_angle_of_continuous
      (c := fun s : unitInterval => w (γ.strand i s))
      (hw.comp ((γ.contMDiff_strand i).continuous.comp continuous_subtype_val))
    exact Circle.fromPath_eq_one_of_angle _ hβ (fun s => hβγ s)
      (angle_eq_of_mk_mem_cFiltration o x ha hw i hβ hβγ)
  have h1 : Path.Homotopic.projLeft (Path.Homotopic.Quotient.mk (γ.loop i)) =
      Path.Homotopic.Quotient.mk (Path.refl (x i : Circle × Circle).1) := hpr continuous_fst
  have h2 : Path.Homotopic.projRight (Path.Homotopic.Quotient.mk (γ.loop i)) =
      Path.Homotopic.Quotient.mk (Path.refl (x i : Circle × Circle).2) := hpr continuous_snd
  have e := Path.Homotopic.prod_projLeft_projRight
    (a₁ := (x i : Circle × Circle).1) (b₁ := (x i : Circle × Circle).2)
    (a₂ := (x i : Circle × Circle).1) (b₂ := (x i : Circle × Circle).2)
    (Path.Homotopic.Quotient.mk (γ.loop i))
  rw [h1, h2, Path.Homotopic.prod_lift] at e
  exact e.symm

/-- The clasper form and the homotopy form of `L_1`: on the torus every `L_k(S, n)`, and so
`L_1(S, n)`, lies in the submonoid `homotopicallyTrivial` of the classes of the string links
that are homotopic to the trivial one with fixed end points. -/
theorem cFiltration_le_homotopicallyTrivial_torus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (x : Fin n ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) (k : ℕ) :
    cFiltration o x k ≤ homotopicallyTrivial :=
  fun a ha => (mem_homotopicallyTrivial_iff_loopClass a).2 fun i =>
    loopClass_eq_one_of_mem_cFiltration_torus o x ha i

/-- The torus carries an orientation and a base point, so that the examples on it are not
void. -/
theorem exists_orientation_and_point :
    Nonempty (Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) ∧
      Nonempty (Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :=
  ⟨⟨Surface.circleOrientation.prod Surface.circleOrientation⟩,
    ⟨⟨fun _ => ⟨(1, 1), TorusStrand.mem_interior_torus _⟩, fun i j _ => Subsingleton.elim i j⟩⟩⟩

end StringLinkClass

end Clasper

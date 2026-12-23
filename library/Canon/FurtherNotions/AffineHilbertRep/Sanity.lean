import Canon.FurtherNotions.AffineHilbertRep
import Canon.FurtherNotions.AffineHilbertRep.Witnesses.Annular
import Canon.FurtherNotions.AffineHilbertRep.Witnesses.CellForm
import Canon.FurtherNotions.AffineHilbertRep.Witnesses.EmptyForm
import Canon.FurtherNotions.AffineHilbertRep.Witnesses.HilbertModule
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.LoopModule
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.CanonicalForm
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.Gram
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.PositiveForm
import Canon.PlanarAlgebra.AnnularTL.LowestWeight.Sanity

/-!
# Tests of Hilbert representations of the affine category

The representations of the annular category are those in which whole turns act trivially, with the
same irreducible ones, equivalences and invariants. At loop values `δ ≥ 2` there are others: the
rotation at the lowest weight `k ≥ 1` may be any scalar of modulus one, and the cell modules of
these parameters carry positive forms. Where they do, their quotient by the null vectors is a
Hilbert representation.
-/

namespace FurtherNotions.AffineHilbertRepSanity

universe u v w

open AnnularTL AnnularTL.DiagramSanity AnnularTL.Witnesses AffineHilbertRep
open scoped ComplexOrder

variable {δ : ℝ}

/-! ### Representations -/

/-- The representations of the annular category are the representations of the affine one in which
diagrams that differ by whole turns act alike. -/
theorem exists_shadedRep_iff (V : AffineHilbertRep.{u} δ) :
    (∃ (W : ShadedRep.{u} δ) (U : ∀ x, V.space x ≃ₗᵢ[ℂ] W.space x),
      ∀ (x y : ShadedObj) (D : ShadedDiagram x y) (v : V.space x),
        U y (V.map D v) = W.map D (U x v)) ↔
    ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y),
      D.1.LooselyEquivalent D'.1 → V.map D = V.map D' := by
  constructor
  · rintro ⟨W, U, hU⟩ x y D D' h
    ext v
    refine (U y).injective ?_
    rw [hU, hU, W.map_eq_of_looselyEquivalent D D' h]
  · intro h
    obtain ⟨W, rfl⟩ := (exists_ofShadedRep_eq_iff V).2 h
    exact ⟨W, fun _ => LinearIsometryEquiv.refl ℂ _, fun _ _ _ _ => rfl⟩

/-- Every representation of the annular category is one of the affine category. -/
theorem exists_of_shadedRep (W : ShadedRep.{u} δ) :
    ∃ (V : AffineHilbertRep.{u} δ) (U : ∀ x, V.space x ≃ₗᵢ[ℂ] W.space x),
      ∀ (x y : ShadedObj) (D : ShadedDiagram x y) (v : V.space x),
        U y (V.map D v) = W.map D (U x v) :=
  ⟨ofShadedRep W, fun _ => LinearIsometryEquiv.refl ℂ _, fun _ _ _ _ => rfl⟩

/-- On two points the rotation by two points is a whole turn. -/
theorem looselyEquivalent_rho_one :
    (Diagram.id 2).LooselyEquivalent (ShadedDiagram.rho 1).1 :=
  ⟨1, rfl⟩

/-- A whole turn need not act as the identity: at loop value two it changes the sign of a nonzero
vector in some irreducible representation. -/
theorem exists_wholeTurn_eq_neg :
    ∃ V : AffineHilbertRep.{0} 2, V.IsIrreducible ∧ ∃ v : V.space (.marked 1),
      v ≠ 0 ∧ V.map (ShadedDiagram.rho 1) v = -v := by
  obtain ⟨V, hV, -, hn, h⟩ := exists_isIrreducible_rotation le_rfl 1 (ω := -1) (by simp)
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked 1))
  exact ⟨V, hV, v, hv, by rw [h, neg_one_smul]⟩

/-- A whole turn of a diagram acts as a whole turn of either circle. -/
theorem map_twist (V : AffineHilbertRep.{u} δ) {x y : ShadedObj} (D : ShadedDiagram x y) (c : ℤ)
    (v : V.space x) :
    V.map ⟨D.1.twist c, D.2.twist c⟩ v =
        V.map ⟨(Diagram.id y.size).twist c, (Diagram.isShaded_id y).twist c⟩ (V.map D v) ∧
      V.map ⟨D.1.twist c, D.2.twist c⟩ v =
        V.map D (V.map ⟨(Diagram.id x.size).twist c, (Diagram.isShaded_id x).twist c⟩ v) := by
  obtain ⟨h1, h2⟩ := Diagram.twist_comp (Diagram.id y.size) D.1 c
  obtain ⟨h3, h4⟩ := Diagram.comp_twist D.1 (Diagram.id x.size) c
  rw [Diagram.id_comp] at h1
  rw [Diagram.circles_id_left] at h2
  rw [Diagram.comp_id] at h3
  rw [Diagram.circles_id_right] at h4
  rw [map_map, map_map]
  simp only [h1, h2, h3, h4, pow_zero, one_smul, and_self]

/-- Two diagrams that compose to the radial one act as inverse operators, up to the loop value for
each erased circle. -/
theorem map_map_of_comp_eq_id (V : AffineHilbertRep.{u} δ) {x y : ShadedObj} {E : ShadedDiagram y x}
    {D : ShadedDiagram x y} (h : E.1.comp D.1 = Diagram.id x.size) (v : V.space x) :
    V.map E (V.map D v) = (δ : ℂ) ^ E.1.circles D.1 • v := by
  rw [map_map]
  simp only [h]
  exact congrArg _ congr($(V.map_id x) v)

/-- Rotations keep lengths. -/
theorem norm_map_rho : ∀ {δ : ℝ} (V : AffineHilbertRep.{0} δ) (k : ℕ+) (v : V.space (.marked k)),
    ‖V.map (ShadedDiagram.rho k) v‖ = ‖v‖ := by
  intro δ V k v
  have ha : (ShadedDiagram.rho k).1.adjoint = Diagram.rotation _ (-2) :=
    (DiagramSanity.adjoint_rotation _ _).1
  have h1 : (ShadedDiagram.rho k).1.adjoint.comp (ShadedDiagram.rho k).1 = Diagram.id _ := by
    rw [ha]
    exact (Diagram.rotation_comp_rotation _ _).1.trans Diagram.rotation_zero
  have h2 : (ShadedDiagram.rho k).1.adjoint.circles (ShadedDiagram.rho k).1 = 0 := by
    rw [ha]
    exact (Diagram.rotation_comp_rotation _ _).2
  have h := V.inner_map (ShadedDiagram.rho k) v (V.map (ShadedDiagram.rho k) v)
  rw [map_map_of_comp_eq_id V h1, h2, pow_zero, one_smul, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)

/-- A cup closed by its cap bounds a disc and counts the loop value. -/
theorem map_cap_cup : ∀ {δ : ℝ} (V : AffineHilbertRep.{0} δ)
    (A : ShadedDiagram (.marked 1) (.empty false)) (B : ShadedDiagram (.empty false) (.marked 1))
    (v : V.space (.empty false)), B.1 = cup → A.1 = B.1.adjoint →
      V.map A (V.map B v) = (δ : ℂ) • v := by
  intro δ V A B v hB hA
  have e : cup.adjoint.comp cup = Diagram.id 0 :=
    Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) (by decide)
  have c : cup.adjoint.circles cup = 1 := by decide
  rw [map_map_of_comp_eq_id V (by rw [hA, hB]; exact e), hA, hB]
  exact congrArg (· • v) ((congrArg _ c).trans (pow_one _))

/-- At a negative loop value the spaces at the unshaded empty circle are zero. -/
theorem eq_zero_of_neg : ∀ {δ : ℝ} (V : AffineHilbertRep.{0} δ), δ < 0 →
    ∀ v : V.space (.empty false), v = 0 := by
  intro δ V hδ v
  let B : ShadedDiagram (.empty false) (.marked 1) := ⟨cup, RepresentationSanity.isShaded_cup⟩
  have i := V.inner_map B v (V.map B v)
  rw [map_cap_cup V _ B v rfl rfl, inner_smul_right] at i
  have n : ‖V.map B v‖ ^ 2 = δ * ‖v‖ ^ 2 :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans ((congrArg Complex.re i).trans
      ((Complex.re_ofReal_mul _ _).trans (congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) _))))
  have h0 : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖V.map B v‖, sq_nonneg ‖v‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-! ### Irreducible representations -/

/-- A representation is irreducible when it is not zero and the diagrams spread every nonzero vector
over all spaces. -/
theorem isIrreducible_iff_dense : ∀ {δ : ℝ} (V : AffineHilbertRep.{0} δ),
    V.IsIrreducible ↔ (∃ x, Nontrivial (V.space x)) ∧ ∀ (x : ShadedObj) (v : V.space x), v ≠ 0 →
      ∀ y, Dense (Submodule.span ℂ (Set.range fun D : ShadedDiagram x y => V.map D v) :
        Set (V.space y)) := by
  intro δ V
  refine and_congr_right fun _ => ⟨fun h x v hv y => ?_, fun h W hc hW => ?_⟩
  · have hinv : ∀ (a b : ShadedObj) (D : ShadedDiagram a b),
        ∀ w ∈ (V.generated v a).topologicalClosure,
          V.map D w ∈ (V.generated v b).topologicalClosure := fun a b D w hw =>
      map_mem_closure (V.map D).continuous hw fun w' hw' => map_mem_generated v a b D w' hw'
    rcases h _ (fun _ => Submodule.isClosed_topologicalClosure _) hinv with h | h
    · have := (h x).le (Submodule.le_topologicalClosure _ (mem_generated v))
      exact absurd ((Submodule.mem_bot ℂ).1 this) hv
    · exact Submodule.dense_iff_topologicalClosure_eq_top.2 (h y)
  · by_cases h0 : ∀ x, W x = ⊥
    · exact Or.inl h0
    · obtain ⟨x, hx⟩ := not_forall.1 h0
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
      refine Or.inr fun y => ?_
      have hle : Submodule.span ℂ (Set.range fun D : ShadedDiagram x y => V.map D v) ≤ W y :=
        Submodule.span_le.2 (by rintro _ ⟨D, rfl⟩; exact hW x y D v hv)
      have hd := (h x v hv0 y).mono hle
      exact SetLike.coe_injective ((hc y).closure_eq.symm.trans hd.closure_eq)

/-- The zero representation is not irreducible. -/
theorem not_isIrreducible_of_subsingleton : ∀ {δ : ℝ} (V : AffineHilbertRep.{0} δ),
    (∀ x, Subsingleton (V.space x)) → ¬ V.IsIrreducible := by
  rintro δ V h ⟨⟨x, hx⟩, -⟩
  exact not_subsingleton _ (h x)

/-- At loop value one all diagrams may act as the identity of a plane: this representation is not
zero and not irreducible. -/
theorem exists_not_isIrreducible :
    ∃ V : AffineHilbertRep.{0} 1, (∀ x, Nontrivial (V.space x)) ∧ ¬ V.IsIrreducible :=
  ⟨ofShadedRep planeRep, fun _ => inferInstanceAs (Nontrivial (EuclideanSpace ℂ (Fin 2))),
    (isIrreducible_ofShadedRep planeRep).not.2 RepresentationSanity.not_isIrreducible_planeRep⟩

/-- Irreducibility passes to equivalent representations. -/
theorem isIrreducible_of_unitarilyEquivalent {V : AffineHilbertRep.{u} δ}
    {W : AffineHilbertRep.{v} δ} (h : V.UnitarilyEquivalent W) (hV : V.IsIrreducible) :
    W.IsIrreducible := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨⟨x, hx⟩, hV⟩ := hV
  refine ⟨⟨x, (U x).toEquiv.nontrivial_congr.1 hx⟩, fun S hc hS => ?_⟩
  refine (hV (fun x => (S x).comap (U x).toLinearEquiv.toLinearMap)
    (fun x => (hc x).preimage (U x).continuous) fun x y D v hv => ?_).imp (fun h x => ?_)
      fun h x => ?_
  · show U y (V.map D v) ∈ S y
    rw [hU]
    exact hS x y D _ hv
  · refine eq_bot_iff.2 fun w hw => ?_
    obtain ⟨v, rfl⟩ := (U x).surjective w
    have : v ∈ (S x).comap (U x).toLinearEquiv.toLinearMap := hw
    rw [h x, Submodule.mem_bot] at this
    rw [this, map_zero]
    exact zero_mem _
  · refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨v, rfl⟩ := (U x).surjective w
    exact (h x).ge (Submodule.mem_top (x := v))

/-! ### Unitary equivalence -/

/-- Unitary equivalence is symmetric. -/
theorem unitarilyEquivalent_symm {V : AffineHilbertRep.{u} δ} {W : AffineHilbertRep.{v} δ}
    (h : V.UnitarilyEquivalent W) : W.UnitarilyEquivalent V := by
  obtain ⟨U, hU⟩ := h
  refine ⟨fun x => (U x).symm, fun x y D a => (U y).injective ?_⟩
  rw [hU, (U y).apply_symm_apply, (U x).apply_symm_apply]

/-- Unitary equivalence is transitive. -/
theorem unitarilyEquivalent_trans {V : AffineHilbertRep.{u} δ} {W : AffineHilbertRep.{v} δ}
    {X : AffineHilbertRep.{w} δ} (h : V.UnitarilyEquivalent W) (h' : W.UnitarilyEquivalent X) :
    V.UnitarilyEquivalent X := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨T, hT⟩ := h'
  exact ⟨fun x => (U x).trans (T x), fun x y D a =>
    (congrArg (T y) (hU x y D a)).trans (hT x y D _)⟩

/-- Unitary equivalence is an equivalence relation. -/
theorem equivalence_unitarilyEquivalent : ∀ δ : ℝ,
    Equivalence (UnitarilyEquivalent : AffineHilbertRep.{0} δ → AffineHilbertRep.{0} δ → Prop) :=
  fun _ =>
  { refl := fun _ => ⟨fun _ => LinearIsometryEquiv.refl ℂ _, fun _ _ _ _ => rfl⟩
    symm := unitarilyEquivalent_symm
    trans := unitarilyEquivalent_trans }

/-- Equivalent representations have the same invariants. -/
theorem hasInvariant_of_unitarilyEquivalent {V : AffineHilbertRep.{u} δ}
    {W : AffineHilbertRep.{v} δ} (h : V.UnitarilyEquivalent W) {inv : Invariant}
    (hV : V.HasInvariant inv) : W.HasInvariant inv := by
  obtain ⟨U, hU⟩ := h
  have hn : ∀ x, Nontrivial (V.space x) → Nontrivial (W.space x) := fun x hx =>
    (U x).toEquiv.nontrivial_congr.1 hx
  have hs : ∀ x, Subsingleton (V.space x) → Subsingleton (W.space x) := fun x hx =>
    (U x).toEquiv.subsingleton_congr.1 hx
  have hscal : ∀ {x : ShadedObj} (D : ShadedDiagram x x) (c : ℂ), (∀ v, V.map D v = c • v) →
      ∀ w, W.map D w = c • w := by
    intro x D c h w
    obtain ⟨v, rfl⟩ := (U x).surjective w
    rw [← hU, h, map_smul]
  rcases inv with ⟨k, ω⟩ | t | s
  · exact ⟨fun x hx => hs x (hV.1 x hx), hn _ hV.2.1, hscal _ _ hV.2.2⟩
  · exact ⟨hV.1.imp fun s => hn _, hV.2.1, fun s => hscal _ _ (hV.2.2 s)⟩
  · refine ⟨hn _ hV.1, hs _ hV.2.1, fun s' w => ?_⟩
    rw [hscal _ 0 (fun v => (hV.2.2 s' v).trans (zero_smul ℂ v).symm) w, zero_smul]

/-! ### Invariants -/

/-- A representation has at most one invariant. -/
theorem hasInvariant_unique : ∀ {δ : ℝ} (V : AffineHilbertRep.{0} δ) (inv inv' : Invariant),
    V.HasInvariant inv → V.HasInvariant inv' → inv = inv' := by
  intro δ V inv inv' h h'
  have key : ∀ {x : ShadedObj}, Nontrivial (V.space x) → ∀ (D : ShadedDiagram x x) {a b : ℂ},
      (∀ v, V.map D v = a • v) → (∀ v, V.map D v = b • v) → a = b := by
    intro x hx D a b ha hb
    obtain ⟨v, hv⟩ := exists_ne (0 : V.space x)
    exact smul_left_injective ℂ hv ((ha v).symm.trans (hb v))
  have weight : ∀ {k : ℕ+} {ω : ℂ} {x : ShadedObj}, V.HasInvariant (.rotation k ω) →
      Nontrivial (V.space x) → (k : ℕ) ≤ x.weight := fun {k ω x} hk hx => by
    by_contra hlt
    exact not_subsingleton _ (hk.1 x (not_le.1 hlt))
  have zero : ∀ {k : ℕ+} {ω : ℂ} {s : Bool}, V.HasInvariant (.rotation k ω) →
      ¬ Nontrivial (V.space (.empty s)) := fun {k ω s} hk hs => by
    have := weight hk hs
    exact absurd this (not_le.2 k.pos)
  have loop_shading : ∀ {t : ℝ} {s : Bool}, V.HasInvariant (.loop t) →
      ¬ V.HasInvariant (.shading s) := fun {t s} ht hs => by
    have := key hs.1 _ (ht.2.2 s) fun v => (hs.2.2 s v).trans (zero_smul ℂ v).symm
    exact ht.2.1.ne' (by exact_mod_cast this)
  rcases inv with ⟨k, ω⟩ | t | s <;> rcases inv' with ⟨k', ω'⟩ | t' | s'
  · obtain rfl : k = k' := PNat.eq (le_antisymm (weight h h'.2.1) (weight h' h.2.1))
    rw [key h.2.1 _ h.2.2 h'.2.2]
  · exact h'.1.elim fun s hs => (zero h hs).elim
  · exact (zero h h'.1).elim
  · exact h.1.elim fun s hs => (zero h' hs).elim
  · obtain ⟨s, hs⟩ := h.1
    rw [show t = t' by exact_mod_cast key hs _ (h.2.2 s) (h'.2.2 s)]
  · exact (loop_shading h h').elim
  · exact (zero h' h.1).elim
  · exact (loop_shading h' h).elim
  · by_cases hs : s = s'
    · rw [hs]
    · obtain rfl : s' = !s := by cases s <;> cases s' <;> simp_all
      exact (not_subsingleton_iff_nontrivial.2 h'.1 h.2.1).elim

/-- An irreducible representation has exactly one invariant, and at the empty circles its spaces
have dimension at most one. -/
theorem existsUnique_hasInvariant {V : AffineHilbertRep.{u} δ} (hV : V.IsIrreducible) :
    (∃! inv : Invariant, V.HasInvariant inv) ∧ ∀ s, Module.rank ℂ (V.space (.empty s)) ≤ 1 := by
  refine ⟨hV.existsUnique_hasInvariant, fun s => ?_⟩
  rcases subsingleton_or_nontrivial (V.space (.empty s)) with hs | hs
  · rw [rank_subsingleton']
    exact zero_le_one
  · obtain ⟨W, rfl⟩ := (exists_ofShadedRep_eq_iff V).2 fun x y D D' h =>
      hV.map_eq_of_looselyEquivalent (s := s) D D' h
    exact (HilbertRep.exists_loop_scalar (fun E D => E.2.comp D.2) (fun D => D.2.adjoint)
      ((isIrreducible_ofShadedRep W).1 hV)
      ⟨⟨.empty s, rfl, hs⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩).1 s

/-- An irreducible representation is determined by its invariant. -/
theorem unitarilyEquivalent_iff_hasInvariant {V : AffineHilbertRep.{u} δ}
    {W : AffineHilbertRep.{v} δ} (hV : V.IsIrreducible) (hW : W.IsIrreducible) {inv : Invariant}
    (h : V.HasInvariant inv) : V.UnitarilyEquivalent W ↔ W.HasInvariant inv :=
  hV.unitarilyEquivalent_iff hW h

/-- The scalar of a rotation has modulus one. -/
theorem norm_eq_one_of_hasInvariant : ∀ {δ : ℝ} (V : AffineHilbertRep.{0} δ) (k : ℕ+) (ω : ℂ),
    V.HasInvariant (.rotation k ω) → ‖ω‖ = 1 := by
  rintro δ V k ω ⟨-, hn, h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked k))
  have := norm_map_rho V k v
  rw [h, norm_smul] at this
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 hv)).1 this

/-- A representation of the annular category has the same invariants on the affine category, and is
irreducible there exactly when it is so on its own. -/
theorem iff_of_shadedRep (V : AffineHilbertRep.{u} δ) (W : ShadedRep.{v} δ)
    (U : ∀ x, V.space x ≃ₗᵢ[ℂ] W.space x)
    (hU : ∀ (x y : ShadedObj) (D : ShadedDiagram x y) (v : V.space x),
      U y (V.map D v) = W.map D (U x v)) :
    (V.IsIrreducible ↔ W.IsIrreducible) ∧
      ∀ inv : Invariant, V.HasInvariant inv ↔ W.HasInvariant inv := by
  have h : V.UnitarilyEquivalent (ofShadedRep W) := ⟨U, hU⟩
  have h' := unitarilyEquivalent_symm h
  rw [← isIrreducible_ofShadedRep]
  refine ⟨⟨isIrreducible_of_unitarilyEquivalent h, isIrreducible_of_unitarilyEquivalent h'⟩,
    fun inv => ?_⟩
  rw [← hasInvariant_ofShadedRep]
  exact ⟨hasInvariant_of_unitarilyEquivalent h, hasInvariant_of_unitarilyEquivalent h'⟩

/-- Representations of the annular category are equivalent on the affine category exactly when they
are so on their own. -/
theorem unitarilyEquivalent_iff_of_shadedRep (V V' : AffineHilbertRep.{u} δ)
    (W W' : ShadedRep.{v} δ) (U : ∀ x, V.space x ≃ₗᵢ[ℂ] W.space x)
    (U' : ∀ x, V'.space x ≃ₗᵢ[ℂ] W'.space x)
    (hU : ∀ (x y : ShadedObj) (D : ShadedDiagram x y) (v : V.space x),
      U y (V.map D v) = W.map D (U x v))
    (hU' : ∀ (x y : ShadedObj) (D : ShadedDiagram x y) (v : V'.space x),
      U' y (V'.map D v) = W'.map D (U' x v)) :
    V.UnitarilyEquivalent V' ↔ W.UnitarilyEquivalent W' := by
  have h : V.UnitarilyEquivalent (ofShadedRep W) := ⟨U, hU⟩
  have h' : V'.UnitarilyEquivalent (ofShadedRep W') := ⟨U', hU'⟩
  rw [← unitarilyEquivalent_ofShadedRep]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · exact unitarilyEquivalent_trans (unitarilyEquivalent_symm h) (unitarilyEquivalent_trans e h')
  · exact unitarilyEquivalent_trans h (unitarilyEquivalent_trans e (unitarilyEquivalent_symm h'))

/-- At a loop value `δ ≥ 2` the rotations of the irreducible representations of lowest weight
`k ≥ 1` are all scalars of modulus one. -/
theorem exists_isIrreducible_rotation_iff : ∀ {δ : ℝ} (k : ℕ+) (ω : ℂ), 2 ≤ δ →
    ((∃ V : AffineHilbertRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant (.rotation k ω)) ↔ ‖ω‖ = 1) :=
  fun k ω hδ => ⟨fun ⟨V, _, h⟩ => norm_eq_one_of_hasInvariant V k ω h,
    exists_isIrreducible_rotation hδ k⟩

/-- A lowest weight says nothing of the larger circles: with two marked points as the smallest
circle, four marked points may have a nonzero space. -/
theorem exists_hasInvariant_rotation_nontrivial : ∀ {δ : ℝ}, 2 ≤ δ → ∃ V : AffineHilbertRep.{0} δ,
    V.HasInvariant (.rotation 1 1) ∧ Nontrivial (V.space (.marked 2)) := by
  intro δ hδ
  obtain ⟨r, hr, rfl⟩ := exists_loopValue_eq_of_two_le hδ
  have h1 : ‖((1 : ℂˣ) : ℂ)‖ = 1 := by simp
  have : Nonempty (Flux 2 4) := ⟨⟨![true, true, true, false], by decide⟩⟩
  exact ⟨turnedRep r hr 1 1 h1, by simpa using hasInvariant_turnedRep hr 1 h1,
    inferInstanceAs (Nontrivial (EuclideanSpace ℂ (Flux 2 4)))⟩

/-- Where whole turns act trivially the scalar of the rotation at `2k` points is a `k`-th root of
unity. -/
theorem isValid_of_hasInvariant {V : AffineHilbertRep.{u} δ}
    (hV : ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y),
      D.1.LooselyEquivalent D'.1 → V.map D = V.map D') {inv : Invariant}
    (h : V.HasInvariant inv) : inv.IsValid := by
  obtain ⟨W, rfl⟩ := (exists_ofShadedRep_eq_iff V).2 hV
  replace h := (hasInvariant_ofShadedRep W inv).1 h
  rcases inv with ⟨k, ω⟩ | t | s
  · have hn := HilbertRep.nontrivial_marked h.1
    obtain ⟨v, hv⟩ := exists_ne (0 : W.space (.marked k))
    have hρ := h.2 v (HilbertRep.mem_lowestWeightVectors h.1 v)
    have hpow : ∀ j : ℕ, (W.map (ShadedDiagram.rho k) ^ j) v = ω ^ j • v := by
      intro j
      induction j with
      | zero => rw [pow_zero, pow_zero, one_smul]; rfl
      | succ j ih =>
        rw [pow_succ', pow_succ, mul_smul, ← hρ, ← map_smul, ← ih]
        rfl
    have h1 := hpow k
    rw [HilbertRep.map_rho_pow_eq_one] at h1
    exact smul_left_injective ℂ hv (h1.symm.trans (one_smul ℂ v).symm)
  · exact h.2.1
  · trivial

/-- Representations with isometric spaces need not be equivalent. -/
theorem exists_isometric_not_unitarilyEquivalent : ∀ {δ : ℝ}, 2 ≤ δ →
    ∃ V W : AffineHilbertRep.{0} δ, (∀ x, Nonempty (V.space x ≃ₗᵢ[ℂ] W.space x)) ∧
      ¬ V.UnitarilyEquivalent W := by
  intro δ hδ
  obtain ⟨r, hr, rfl⟩ := exists_loopValue_eq_of_two_le hδ
  obtain ⟨z, hz, hz2⟩ := exists_sq_eq_of_norm_eq_one (ω := -1) (by simp)
  have h1 : ‖((1 : ℂˣ) : ℂ)‖ = 1 := by simp
  refine ⟨turnedRep r hr 1 1 h1, turnedRep r hr 1 z hz,
    fun x => ⟨LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Flux (2 * (1 : ℕ+)) x.size))⟩,
    fun h => ?_⟩
  have h1 := hasInvariant_unique _ _ _ (hasInvariant_of_unitarilyEquivalent h
    (hasInvariant_turnedRep hr 1 h1)) (hasInvariant_turnedRep hr 1 hz)
  have h2 := (Invariant.rotation.inj h1).2
  rw [hz2] at h2
  norm_num at h2

/-- The other invariants occur as well: `(0, 1)` at loop value one, `(0, 9)` at loop value three and
`(0, 0, ±)` at loop value zero. -/
theorem exists_hasInvariant_loop_and_shading :
    (∃ V : AffineHilbertRep.{0} 1, V.IsIrreducible ∧ V.HasInvariant (.loop 1)) ∧
      (∃ V : AffineHilbertRep.{0} ((3 : ℕ) : ℝ), V.HasInvariant (.loop 9)) ∧
      (∃ V : AffineHilbertRep.{0} 0, V.IsIrreducible ∧ V.HasInvariant (.shading false)) ∧
      ∃ V : AffineHilbertRep.{0} 0, V.HasInvariant (.shading true) := by
  refine ⟨⟨ofShadedRep lineRep,
    (isIrreducible_ofShadedRep _).2 RepresentationSanity.isIrreducible_lineRep,
    (hasInvariant_ofShadedRep _ _).2 LowestWeightSanity.hasInvariant_lineRep.1⟩, ?_, ?_, ?_⟩
  · obtain ⟨V, hV, -⟩ := LowestWeightSanity.exists_hasInvariant_loop_nine
    exact ⟨ofShadedRep V, (hasInvariant_ofShadedRep _ _).2 hV⟩
  · obtain ⟨⟨V, h, -, -, hi, -⟩, -⟩ := LowestWeightSanity.exists_hasInvariant_shading
    exact ⟨ofShadedRep V, (isIrreducible_ofShadedRep _).2 h, (hasInvariant_ofShadedRep _ _).2 hi⟩
  · obtain ⟨V, hV, -⟩ := LowestWeightSanity.exists_hasInvariant_shading_true
    exact ⟨ofShadedRep V, (hasInvariant_ofShadedRep _ _).2 hV⟩

/-! ### Positive forms on cell modules -/

/-- Turning the generator of a cell module by one point either way. -/
theorem act_rotation_generator {t : ℕ} (ht : 0 < t) (δ : ℂ) (z : ℂˣ) :
    CellModule.act δ z (Diagram.rotation t 1) (CellModule.value z (Diagram.id t)) =
        (z : ℂ) • CellModule.value z (Diagram.id t) ∧
      CellModule.act δ z (Diagram.rotation t 1).adjoint (CellModule.value z (Diagram.id t)) =
        (z : ℂ)⁻¹ • CellModule.value z (Diagram.id t) := by
  rw [CellModule.act_value, CellModule.act_value, Diagram.comp_id, Diagram.comp_id,
    Diagram.circles_id_right, Diagram.circles_id_right, pow_zero, one_smul, one_smul,
    (DiagramSanity.adjoint_rotation _ _).1]
  refine ⟨CellModule.value_shiftInner ht (Diagram.id t), ?_⟩
  have h := CellModule.value_shiftInner (z := z) ht (Diagram.rotation t (-1))
  have h0 : (Diagram.rotation t (-1)).shiftInner 1 = Diagram.id t := by
    rw [← (Diagram.comp_rotation _ 1).1, (Diagram.rotation_comp_rotation _ _).1]
    exact Diagram.rotation_zero
  rw [h0] at h
  rw [h, smul_smul, inv_mul_cancel₀ z.ne_zero, one_smul]

/-- A cell module with `t ≥ 1` carries a positive form only if `z` has modulus one. -/
theorem norm_eq_one_of_carriesPositiveCellForm : ∀ {δ : ℝ} {t : ℕ} {z : ℂˣ}, 0 < t →
    CarriesPositiveCellForm t z δ → ‖(z : ℂ)‖ = 1 := by
  rintro δ t z ht ⟨B, hB, -, h1⟩
  have h := hB t t (Diagram.rotation t 1) (CellModule.value z (Diagram.id t))
    (CellModule.value z (Diagram.id t))
  rw [(act_rotation_generator ht δ z).1, (act_rotation_generator ht δ z).2, map_smulₛₗ,
    LinearMap.smul_apply, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  have h2 : (starRingEnd ℂ) (z : ℂ) * z = 1 := by rw [h, inv_mul_cancel₀ z.ne_zero]
  rw [Complex.conj_mul'] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h2)

/-- At a loop value `δ ≥ 2` the cell modules with `t ≥ 1` and `‖z‖ = 1` carry a positive form, and
no others. -/
theorem carriesPositiveCellForm_iff_of_two_le : ∀ {δ : ℝ} {t : ℕ} (z : ℂˣ), 2 ≤ δ → 0 < t →
    (CarriesPositiveCellForm t z δ ↔ ‖(z : ℂ)‖ = 1) := fun _ hδ ht =>
  ⟨norm_eq_one_of_carriesPositiveCellForm ht, carriesPositiveCellForm_of_two_le hδ ht⟩

/-- The four caps at four points show that a positive form on the cell modules `W_{2,z}` needs a
loop value of at least `√2`, and at `√2` that `z ^ 2 = -1`. -/
theorem le_of_carriesPositiveCellForm_two : ∀ {δ : ℝ} {z : ℂˣ}, CarriesPositiveCellForm 2 z δ →
    √2 ≤ δ ∧ (δ = √2 → (z : ℂ) ^ 2 = -1) := by
  rintro δ z ⟨B, hB, hpos, h1⟩
  let g : CellModule 2 z 2 := CellModule.value z (Diagram.id 2)
  let u : ℕ → CellModule 2 z 4 := fun i => CellModule.value z (Diagram.capAt 2 i).adjoint
  have gram : ∀ i j : ℕ, B 4 (u i) (u j) =
      (δ : ℂ) ^ (Diagram.capAt 2 i).circles (Diagram.capAt 2 j).adjoint *
        B 2 g (CellModule.value z ((Diagram.capAt 2 i).comp (Diagram.capAt 2 j).adjoint)) := by
    intro i j
    have h := hB 2 4 (Diagram.capAt 2 i).adjoint g (u j)
    rw [CellModule.act_value, Diagram.comp_id, Diagram.circles_id_right, pow_zero, one_smul,
      Diagram.adjoint_adjoint, CellModule.act_value, map_smul, smul_eq_mul] at h
    exact h
  have hsymm := conj_apply_of_real (B 4) fun v => (hpos 4 v).2
  obtain ⟨hs, hn, ⟨h03, c03⟩, h02, h13⟩ := capAt_comp_capAt
  have self : ∀ i : Fin 4, B 4 (u i) (u i) = δ := fun i => by
    rw [gram, (hs i).1, (hs i).2, h1, pow_one, mul_one]
  have next : ∀ i : Fin 3, B 4 (u i) (u (i + 1 : ℕ)) = 1 := fun i => by
    rw [gram, (hn i).1, (hn i).2, h1, pow_zero, mul_one]
  have far : ∀ i : ℕ,
      ((Diagram.capAt 2 i).comp (Diagram.capAt 2 (i + 2 : ℕ)).adjoint).throughCount = 0 →
        B 4 (u i) (u (i + 2)) = 0 := fun i h => by
    rw [gram, CellModule.value, dif_neg (by rw [h]; decide), map_zero, mul_zero]
  have h01 : B 4 (u 0) (u 1) = 1 := next 0
  have h12 : B 4 (u 1) (u 2) = 1 := next 1
  have h23 : B 4 (u 2) (u 3) = 1 := next 2
  have h02' : B 4 (u 0) (u 2) = 0 := far 0 h02
  have h13' : B 4 (u 1) (u 3) = 0 := far 1 h13
  have h10 : B 4 (u 1) (u 0) = 1 := by rw [← hsymm, h01, map_one]
  have h21 : B 4 (u 2) (u 1) = 1 := by rw [← hsymm, h12, map_one]
  have h20 : B 4 (u 2) (u 0) = 0 := by rw [← hsymm, h02', map_zero]
  let w : CellModule 2 z 4 := u 0 - ((√2 : ℝ) : ℂ) • u 1 + u 2
  have hw : B 4 w w = ((4 * (δ - √2) : ℝ) : ℂ) := by
    have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp only [w, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, map_smulₛₗ,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.conj_ofReal, h01, h12, h02', h10,
      h21, h20, show B 4 (u 0) (u 0) = δ from self 0, show B 4 (u 1) (u 1) = δ from self 1,
      show B 4 (u 2) (u 2) = δ from self 2]
    push_cast
    linear_combination (δ : ℂ) * h2
  have hle : √2 ≤ δ := by
    have := (hpos 4 w).1
    rw [hw, Complex.ofReal_re] at this
    linarith
  refine ⟨hle, fun hδ => ?_⟩
  have h := apply_eq_zero_of_self_eq_zero (B 4) (hpos 4) (w := w) (by rw [hw, hδ]; simp) (u 3)
  simp only [w, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, h13', mul_zero, sub_zero, h23] at h
  have hrot : (z : ℂ) ^ 2 * B 4 (u 0) (u 3) = 1 := by
    have hv : ((z : ℂ) ^ 2) • CellModule.value z (Diagram.rotation 2 (-2)) = g := by
      rw [sq, mul_smul, ← CellModule.value_shiftInner two_pos,
        ← CellModule.value_shiftInner two_pos]
      refine congrArg _ (Winding.diagram_ext ?_ ?_) <;> decide
    rw [show B 4 (u 0) (u 3) = _ from gram 0 3, Nat.cast_zero, Nat.cast_ofNat, h03, c03, pow_zero,
      one_mul, ← smul_eq_mul, ← map_smul, hv, h1]
  linear_combination (z : ℂ) ^ 2 * h - hrot

/-- When all closed curves are worth one, the cell modules without curves through carry a positive
form. -/
theorem carriesPositiveCellForm_zero_one : ∀ {z : ℂˣ}, (z : ℂ) + (z⁻¹ : ℂˣ) = 1 →
    CarriesPositiveCellForm 0 z 1 := by
  intro z hz
  refine ⟨fun n => ((innerₛₗ ℂ).comp (coeffSum z n)).compl₂ (coeffSum z n), fun n p a v w => ?_,
    fun n v => ?_, ?_⟩
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply,
      Complex.ofReal_one, coeffSum_act hz]
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply]
    exact ⟨inner_self_nonneg (𝕜 := ℂ) (x := coeffSum z n v),
      inner_self_im (𝕜 := ℂ) (coeffSum z n v)⟩
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, coeffSum_value hz]
    simp

/-- A closed curve around the hole is worth a real number when the cell modules carry a positive
form. -/
theorem conj_add_inv_of_carriesPositiveCellForm {t : ℕ} {z : ℂˣ}
    (h : CarriesPositiveCellForm t z δ) :
    (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨B, hB, -, h1⟩ := h
    have h2 := hB 0 0 (Diagram.concentric 1) (CellModule.value z (Diagram.id 0))
      (CellModule.value z (Diagram.id 0))
    have h3 : CellModule.act δ z (Diagram.concentric 1) (CellModule.value z (Diagram.id 0)) =
        ((z : ℂ) + (z⁻¹ : ℂˣ)) • CellModule.value z (Diagram.id 0) := by
      have ht : ∀ D : Diagram 0 0, D.throughCount = 0 := fun D =>
        (Diagram.throughCount_eq_iff _).2 fun x => x.2.elim0
      rw [CellModule.act_value, Diagram.circles_id_right, pow_zero, one_smul, Diagram.comp_id,
        CellModule.value, dif_pos (ht _), CellModule.value, dif_pos (ht _), smul_smul, ← pow_succ']
      refine congrArg₂ (· • ·) rfl (congrArg _ (CellDiagram.ext (Diagram.ext ?_ rfl)))
      exact funext fun x => by rcases x with x | x <;> exact x.2.elim0
    have h4 : (Diagram.concentric 1).adjoint = Diagram.concentric 1 :=
      Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) rfl
    rw [h4, h3, map_smulₛₗ, LinearMap.smul_apply, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at h2
    exact h2
  · have hz := norm_eq_one_of_carriesPositiveCellForm ht h
    rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj hz, map_add, Complex.conj_conj, add_comm]

/-- An invariant form is determined by its value at the generator. -/
theorem existsUnique_form {t : ℕ} {z : ℂˣ} (h : CarriesPositiveCellForm t z δ) :
    ∃! B : ∀ n, CellModule t z n →ₗ⋆[ℂ] CellModule t z n →ₗ[ℂ] ℂ,
      (∀ (n p : ℕ) (a : Diagram n p) (v : CellModule t z n) (w : CellModule t z p),
        B p (CellModule.act δ z a v) w = B n v (CellModule.act δ z a.adjoint w)) ∧
      B t (CellModule.value z (Diagram.id t)) (CellModule.value z (Diagram.id t)) = 1 := by
  have hz : 0 < t → ‖(z : ℂ)‖ = 1 := fun ht => norm_eq_one_of_carriesPositiveCellForm ht h
  obtain ⟨B, hB, -, h1⟩ := h
  refine ⟨B, ⟨hB, h1⟩, fun B' hB' => funext fun n => ?_⟩
  rw [eq_canonicalForm hz hB h1, eq_canonicalForm hz hB'.1 hB'.2]

/-- The coefficient of `D* ∘ D'` at the generator of `W_{t,z}(t)`, each erased circle counting the
loop value, gives the product of two diagrams. The cell modules carry a positive form exactly when
`z` has modulus one, or `t = 0` and `z + z⁻¹` is real, and no combination of diagrams has a negative
square. -/
theorem carriesPositiveCellForm_iff_gram {t : ℕ} {z : ℂˣ} :
    CarriesPositiveCellForm t z δ ↔ (0 < t → ‖(z : ℂ)‖ = 1) ∧
      (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ) ∧
      ∀ (n : ℕ) (c : CellDiagram t n →₀ ℂ),
        0 ≤ c.sum fun D a => c.sum fun D' b => (starRingEnd ℂ) a * b *
          ((δ : ℂ) ^ D.diagram.adjoint.circles D'.diagram *
            generatorCoeff t z (CellModule.value z (D.diagram.adjoint.comp D'.diagram))) := by
  constructor
  · intro h
    have hz : 0 < t → ‖(z : ℂ)‖ = 1 := fun ht => norm_eq_one_of_carriesPositiveCellForm ht h
    refine ⟨hz, conj_add_inv_of_carriesPositiveCellForm h, fun n c => ?_⟩
    obtain ⟨B, hB, hpos, h1⟩ := h
    rw [← canonicalForm_mk hz, ← eq_canonicalForm hz hB h1]
    exact Complex.nonneg_iff.2 ⟨(hpos _ _).1, (hpos _ _).2.symm⟩
  · rintro ⟨hz, hr, h⟩
    refine ⟨canonicalForm δ hz, fun n p a v w => canonicalForm_act hz hr a v w, fun n v => ?_,
      canonicalForm_id hz hr⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have h1 := Complex.nonneg_iff.1 (h n c)
    rw [← canonicalForm_mk hz] at h1
    exact ⟨h1.1, h1.2.symm⟩

/-- The cell modules `W_{2k,z}` carry a positive form exactly when their Hilbert module exists: a
Hilbert representation that is a quotient of them and in which the generator has length one. -/
theorem carriesPositiveCellForm_iff_exists_quotient : ∀ {δ : ℝ} (k : ℕ+) (z : ℂˣ),
    CarriesPositiveCellForm (2 * k) z δ ↔
      ∃ (V : AffineHilbertRep.{0} δ)
        (q : ∀ x : ShadedObj, CellModule (2 * k) z x.size →ₗ[ℂ] V.space x),
        (∀ x, Function.Surjective (q x)) ∧
        (∀ (x y : ShadedObj) (D : ShadedDiagram x y) (u : CellModule (2 * k) z x.size),
          V.map D (q x u) = q y (CellModule.act δ z D.1 u)) ∧
        ‖q (.marked k) (CellModule.value z (Diagram.id (2 * k)))‖ = 1 :=
  fun k _ => FurtherNotions.carriesPositiveCellForm_iff_exists_quotient k

/-- The same without curves through: the generators at both empty circles have length one. -/
theorem carriesPositiveCellForm_zero_iff_exists_quotient : ∀ {δ : ℝ} (z : ℂˣ),
    CarriesPositiveCellForm 0 z δ ↔
      ∃ (V : AffineHilbertRep.{0} δ) (q : ∀ x : ShadedObj, CellModule 0 z x.size →ₗ[ℂ] V.space x),
        (∀ x, Function.Surjective (q x)) ∧
        (∀ (x y : ShadedObj) (D : ShadedDiagram x y) (u : CellModule 0 z x.size),
          V.map D (q x u) = q y (CellModule.act δ z D.1 u)) ∧
        ∀ s, ‖q (.empty s) (CellModule.value z (Diagram.id 0))‖ = 1 :=
  fun _ => FurtherNotions.carriesPositiveCellForm_zero_iff_exists_quotient

/-- A positive form on the cell modules without curves through needs a loop value that is not
negative. -/
theorem nonneg_of_carriesPositiveCellForm : ∀ {δ : ℝ} {z : ℂˣ}, CarriesPositiveCellForm 0 z δ →
    0 ≤ δ := by
  rintro δ z ⟨B, hB, hpos, h1⟩
  have h := hB 0 2 (Diagram.capAt 0 0).adjoint (CellModule.value z (Diagram.id 0))
    (CellModule.value z (Diagram.capAt 0 0).adjoint)
  have e : (Diagram.capAt 0 0).comp (Diagram.capAt 0 0).adjoint = Diagram.id 0 :=
    Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) (by decide)
  have c : (Diagram.capAt 0 0).circles (Diagram.capAt 0 0).adjoint = 1 := by decide
  rw [CellModule.act_value, Diagram.comp_id, Diagram.circles_id_right, pow_zero, one_smul,
    Diagram.adjoint_adjoint, CellModule.act_value, e, c, pow_one, map_smul, h1, smul_eq_mul,
    mul_one] at h
  have := (hpos 2 (CellModule.value z (Diagram.capAt 0 0).adjoint)).1
  rw [h] at this
  exact_mod_cast this

/-- If `z ^ 2` is a `k`-th root of unity, the cell modules `W_{2k,z}` carry a positive form exactly
when the lowest weight module of `(k, z ^ 2)` over the annular category does. -/
theorem carriesPositiveCellForm_iff_carriesPositiveForm (k : ℕ+) {z : ℂˣ}
    (hz : ((z : ℂ) ^ 2) ^ (k : ℕ) = 1) :
    CarriesPositiveCellForm (2 * k) z δ ↔
      (Invariant.rotation k ((z : ℂ) ^ 2)).CarriesPositiveForm δ := by
  refine ⟨carriesPositiveForm_of_cellForm (.rotation k _) (relations_rotation_le_ker k hz),
    fun h => ?_⟩
  obtain ⟨V, -, hV⟩ := Invariant.exists_irreducible_of_carriesPositiveForm
    (.rotation k ((z : ℂ) ^ 2)) hz h
  exact ((hasInvariant_ofShadedRep V _).2 hV).carriesPositiveCellForm

/-- If a closed curve around the hole is worth `μ = z + z⁻¹ > 0`, the cell modules `W_{0,z}` carry a
positive form exactly when the lowest weight module over the annular category in which two such
curves are worth `μ ^ 2` does; if it is worth zero, exactly when those of both shadings do. -/
theorem carriesPositiveCellForm_zero_iff {μ : ℝ} {z : ℂˣ} (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = μ) :
    (0 < μ → (CarriesPositiveCellForm 0 z δ ↔ (Invariant.loop (μ ^ 2)).CarriesPositiveForm δ)) ∧
      (μ = 0 →
        (CarriesPositiveCellForm 0 z δ ↔ ∀ s, (Invariant.shading s).CarriesPositiveForm δ)) := by
  refine ⟨fun hμ => ⟨carriesPositiveForm_of_cellForm (.loop (μ ^ 2))
    (relations_loop_le_ker (by rw [hz, Complex.ofReal_pow])), fun h => ?_⟩, ?_⟩
  · obtain ⟨V, -, hV⟩ := Invariant.exists_irreducible_of_carriesPositiveForm
      (.loop (μ ^ 2)) (pow_pos hμ 2) h
    exact carriesPositiveCellForm_zero_of_loop hμ hz ((hasInvariant_ofShadedRep V _).2 hV)
  · rintro rfl
    rw [Complex.ofReal_zero] at hz
    refine ⟨fun h s => carriesPositiveForm_of_cellForm (.shading s)
      (relations_shading_le_ker s hz) h, fun h => ?_⟩
    choose V _ hV using fun s => Invariant.exists_irreducible_of_carriesPositiveForm
      (.shading s) trivial (h s)
    exact carriesPositiveCellForm_zero_of_shading hz fun s =>
      (hasInvariant_ofShadedRep (V s) _).2 (hV s)

/-- A closed curve around the hole is worth at most the loop value in absolute terms. -/
theorem norm_le_of_carriesPositiveCellForm_zero : ∀ {δ : ℝ} {z : ℂˣ},
    CarriesPositiveCellForm 0 z δ → ‖(z : ℂ) + (z⁻¹ : ℂˣ)‖ ≤ δ := by
  intro δ z h
  have hr := conj_add_inv_of_carriesPositiveCellForm h
  obtain ⟨μ, hμ⟩ := Complex.conj_eq_iff_real.1 hr
  obtain ⟨B, hB, hpos, h1⟩ := h
  let u : ℕ → CellModule 0 z 2 := fun i => CellModule.value z (Diagram.capAt 0 i).adjoint
  have gram : ∀ i j : ℕ, B 2 (u i) (u j) =
      (δ : ℂ) ^ (Diagram.capAt 0 i).circles (Diagram.capAt 0 j).adjoint *
        (μ : ℂ) ^ ((Diagram.capAt 0 i).comp (Diagram.capAt 0 j).adjoint).loops := by
    intro i j
    have h := hB 0 2 (Diagram.capAt 0 i).adjoint (CellModule.value z (Diagram.id 0)) (u j)
    rw [CellModule.act_value, Diagram.comp_id, Diagram.circles_id_right, pow_zero, one_smul,
      Diagram.adjoint_adjoint, CellModule.act_value, map_smul, smul_eq_mul,
      value_of_arc_eq (D := Diagram.id 0) (e := ((Diagram.capAt 0 i).comp
        (Diagram.capAt 0 j).adjoint).loops) (funext fun x => by
          rcases x with x | x <;> exact x.2.elim0) (add_zero _).symm, map_smul, h1, hμ,
      smul_eq_mul, mul_one] at h
    exact h
  have g : ∀ i j : Fin 2, B 2 (u i) (u j) = if i = j then (δ : ℂ) else μ := by
    intro i j
    have hc : ∀ i j : Fin 2, (Diagram.capAt 0 (i : ℕ)).circles (Diagram.capAt 0 (j : ℕ)).adjoint =
        if i = j then 1 else 0 := by decide
    have hl : ∀ i j : Fin 2,
        ((Diagram.capAt 0 (i : ℕ)).comp (Diagram.capAt 0 (j : ℕ)).adjoint).loops =
          if i = j then 0 else 1 := by decide
    rw [gram, hc, hl]
    split_ifs <;> simp
  have key : ∀ c : ℝ, c * c = 1 → 0 ≤ δ - c * μ := fun c hc => by
    have h := (hpos 2 (u 0 - (c : ℂ) • u 1)).1
    have hc' : (c : ℂ) * c = 1 := by exact_mod_cast hc
    have h2 : B 2 (u 0 - (c : ℂ) • u 1) (u 0 - (c : ℂ) • u 1) = ((2 * (δ - c * μ) : ℝ) : ℂ) := by
      simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        RingHom.id_apply, Complex.conj_ofReal, show B 2 (u 0) (u 0) = δ from g 0 0,
        show B 2 (u 0) (u 1) = μ from g 0 1, show B 2 (u 1) (u 0) = μ from g 1 0,
        show B 2 (u 1) (u 1) = δ from g 1 1]
      push_cast
      linear_combination (δ : ℂ) * hc'
    rw [h2, Complex.ofReal_re] at h
    linarith
  rw [hμ, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h3 := key 1 (by norm_num)
  have h4 := key (-1) (by norm_num)
  constructor <;> linarith

/-- The square root of the scalar of two curves around the hole is at most the loop value. -/
theorem sqrt_le_of_hasInvariant_loop {V : AffineHilbertRep.{u} δ} {t : ℝ}
    (h : V.HasInvariant (.loop t)) : √t ≤ δ := by
  have ht : 0 < √t := Real.sqrt_pos.2 h.2.1
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self ((((√t : ℝ) : ℂ) / 2) ^ 2 - 1)
  let z : ℂˣ := ⟨((√t : ℝ) : ℂ) / 2 + w, ((√t : ℝ) : ℂ) / 2 - w, by linear_combination hw,
    by linear_combination hw⟩
  have hz : (z : ℂ) + (z⁻¹ : ℂˣ) = (√t : ℝ) := by
    show ((√t : ℝ) : ℂ) / 2 + w + (((√t : ℝ) : ℂ) / 2 - w) = _
    ring
  have := norm_le_of_carriesPositiveCellForm_zero (carriesPositiveCellForm_zero_of_loop ht hz
    (by rwa [Real.sq_sqrt h.2.1.le]))
  rwa [hz, Complex.norm_real, Real.norm_of_nonneg ht.le] at this

/-- Above loop value two, a closed curve around the hole may be worth less than the loop value. -/
theorem carriesPositiveCellForm_zero_of_two_lt : ∀ {δ : ℝ}, 2 < δ →
    CarriesPositiveCellForm 0 1 δ ∧ ‖((1 : ℂˣ) : ℂ) + ((1 : ℂˣ)⁻¹ : ℂˣ)‖ < δ := by
  intro δ hδ
  have h : ((1 : ℂˣ) : ℂ) + ((1 : ℂˣ)⁻¹ : ℂˣ) = (2 : ℝ) := by simp; norm_num
  refine ⟨((carriesPositiveCellForm_zero_iff h).1 two_pos).2 ?_, ?_⟩
  · rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Oriented.carriesPositiveForm_loop_four hδ
  · rw [h]
    simpa using hδ

end FurtherNotions.AffineHilbertRepSanity

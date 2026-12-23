import Canon.FurtherTheory.StolzTeichner.SuperPlane
import Canon.Lemmas.FurtherTheory.StolzTeichner.Covering
import Canon.Lemmas.FurtherTheory.StolzTeichner.Flip
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry
import Canon.Lemmas.FurtherTheory.StolzTeichner.Rigidity
import Canon.Lemmas.FurtherTheory.StolzTeichner.TurnedFamily

/-!
# Tests for super Euclidean surfaces
-/

noncomputable section

universe u

namespace FurtherTheory.SuperPlaneTests

open CSManifold TopologicalSpace Set
open scoped Manifold ContDiff

variable {M S : CSManifold.{u}} {V : Opens S.space} {W : Opens M.space}

section Points

/-- The points of the plane over `T` are the morphisms from `T` to `ℝ^{2|1}`. -/
theorem exists_planePoint_equiv (T : CSManifold.{0}) :
    ∃ e : PlanePoint T ⊤ ≃ Hom T (superDomain 2 1 ⊤), ∀ m,
      (e m).onGlobal (evenCoord 0 + Complex.I • evenCoord 1) = m.z ∧
        (e m).onGlobal (evenCoord 0 - Complex.I • evenCoord 1) = m.zbar ∧
          (e m).onGlobal (oddCoord 0) = m.θ := by
  have h : Function.Bijective fun f : Hom T (superDomain 2 1 ⊤) => (standardPoint 0 ⊤).comp f := by
    refine (Function.bijective_iff_existsUnique _).2 fun m => ?_
    obtain ⟨f, -, hf⟩ := CSManifold.existsUnique_hom (p := 0) (q := 0) (W := ⊤) T Fin.elim0
      Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) fun _ => ⟨0, trivial, fun i => i.elim0⟩
    refine (existsUnique_congr fun g => ?_).1 (existsUnique_toPlane (D := ⊤) (V := ⊤)
      (fun _ _ => trivial) f m fun t => (m.conj t trivial).imp fun _ hw => ⟨hw.1, trivial⟩)
    exact (and_iff_right (hf _ ⟨fun i => i.elim0, fun i => i.elim0⟩)).trans
      (PlanePoint.ext_iff (x := (standardPoint 0 ⊤).comp g)).symm
  exact ⟨(Equiv.ofBijective _ h).symm, fun m =>
    PlanePoint.ext_iff.1 ((Equiv.ofBijective _ h).apply_symm_apply m)⟩

theorem eq_algebraMap {M : Type*} [AddCommGroup M] [Module ℂ M] [Subsingleton M]
    (w : ExteriorAlgebra ℂ M) : w = algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv w) := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => rw [ExteriorAlgebra.algebraMap_leftInverse]
  | ι m => rw [Subsingleton.elim m 0, map_zero, map_zero, map_zero]
  | mul a b ha hb => rw [map_mul, map_mul, ← ha, ← hb]
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]

/-- Over an ordinary manifold the points of the plane are the smooth complex functions. -/
theorem existsUnique_planePoint {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → ℂ} (hf : ContDiffOn ℝ ∞ f V) :
    ∃! m : PlanePoint (superDomain p 0 V) ⊤, ∀ x, (superDomain p 0 V).HasValue m.z x (f x.1) := by
  have key : ∀ {a b : (superDomain p 0 V).functions ⊤}, (∀ x c, (superDomain p 0 V).HasValue a x c →
      (superDomain p 0 V).HasValue b x c) → a = b := fun {a b} h => by
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨_, x, -, rfl⟩ := y
    have := (hasValue_superDomain_iff (V := ⊤) (x := x) trivial).1
      (h x _ ((hasValue_superDomain_iff (V := ⊤) trivial).2 rfl))
    exact (eq_algebraMap _).trans ((congrArg _ this.symm).trans (eq_algebraMap _).symm)
  have h0 : ∀ (m : PlanePoint (superDomain p 0 V) ⊤) x, (superDomain p 0 V).HasValue m.θ x 0 :=
    fun m x => by
      have h := hasValue_mul_of_odd (U := ⊤) (x := x) trivial m.parity_θ 1
      rwa [mul_one] at h
  refine ⟨smoothPoint 0 hf, fun x => hasValue_ofSmooth (U := ⊤) _ x trivial, fun m hm => ?_⟩
  have h : ∀ x, (superDomain p 0 V).HasValue m.zbar x (starRingEnd ℂ (f x.1)) := fun x => by
    obtain ⟨c, hc, hc'⟩ := m.conj x trivial
    rwa [(hm x).unique (U := ⊤) trivial hc]
  refine PlanePoint.ext (key fun x c hc => ?_) (key fun x c hc => ?_) (key fun x c hc => ?_)
  · rw [hc.unique (U := ⊤) trivial (hm x)]
    exact hasValue_ofSmooth (U := ⊤) _ x trivial
  · rw [hc.unique (U := ⊤) trivial (h x)]
    exact hasValue_ofSmooth (U := ⊤) _ x trivial
  · rw [hc.unique (U := ⊤) trivial (h0 m x)]
    exact h0 _ x

/-- Over `ℝ^{0|2}` the coordinate `z̄` of a point is not determined by `z`. -/
theorem exists_zbar_ne : ∃ m m' : PlanePoint (superDomain 0 2 ⊤) ⊤,
    m.z = m'.z ∧ m.θ = m'.θ ∧ m.zbar ≠ m'.zbar :=
  ⟨{ PlanePoint.origin with
      zbar := oddCoord 0 * oddCoord 1
      parity_zbar := by rw [map_mul, parity_oddCoord, parity_oddCoord, neg_mul_neg]
      conj := fun x hx => by
        obtain ⟨φ, hφ⟩ := exists_value _ hx
        refine ⟨0, (hφ _ _).2 (map_zero φ), ?_⟩
        rw [map_zero]
        exact hasValue_mul_of_odd hx (parity_oddCoord 0) _ },
    .origin, rfl, rfl, oddCoord_mul_ne_zero (W := ⊤) ⟨0, trivial⟩ (by decide)⟩

end Points

section Group

/-- The product of two isometries acts as their composite. -/
theorem mul_act (g h : PlaneIsometry S V) (m : PlanePoint S V) :
    (g.mul h).act m = g.act (h.act m) :=
  PlaneIsometry.mul_act g h m

/-- The isometries over an open set form a group. -/
theorem exists_group : ∃ G : Group (PlaneIsometry S V), ∀ g h, G.mul g h = g.mul h :=
  ⟨inferInstance, fun _ _ => rfl⟩

/-- Every isometry is the product of exactly one translation and one rotation. -/
theorem existsUnique_mul (g : PlaneIsometry S V) : ∃! k : PlaneIsometry S V × PlaneIsometry S V,
    k.1.spin = 1 ∧ k.2.shift = .origin ∧ k.1.mul k.2 = g := by
  have h : ∀ k : PlaneIsometry S V, k.act .origin = k.shift := fun k =>
    congrArg PlaneIsometry.shift (mul_one k)
  refine ⟨(g.shift.translation, { g with shift := .origin }),
    ⟨rfl, rfl, PlaneIsometry.ext (h _) (one_mul _)⟩, ?_⟩
  rintro ⟨⟨a, _, _, _⟩, ⟨_, v, _, _⟩⟩ ⟨rfl, rfl, rfl⟩
  exact Prod.ext (PlaneIsometry.ext (h _).symm rfl) (PlaneIsometry.ext rfl (one_mul _).symm)

/-- The translations are multiplied like the points of the plane, with the odd term in `z̄`. -/
theorem mul_shift {g h : PlaneIsometry S V} (hg : g.spin = 1) :
    (g.mul h).shift.z = g.shift.z + h.shift.z ∧
      (g.mul h).shift.zbar = g.shift.zbar + h.shift.zbar + g.shift.θ * h.shift.θ ∧
      (g.mul h).shift.θ = g.shift.θ + h.shift.θ := by
  have hi : (↑g.spin⁻¹ : S.functions V) = 1 := by rw [hg, inv_one, Units.val_one]
  have hv : (g.spin : S.functions V) = 1 := by rw [hg, Units.val_one]
  change g.shift.z + g.spin ^ 2 * h.shift.z = _ ∧ g.shift.zbar + ↑g.spin⁻¹ ^ 2 * h.shift.zbar +
    g.shift.θ * (↑g.spin⁻¹ * h.shift.θ) = _ ∧ g.shift.θ + ↑g.spin⁻¹ * h.shift.θ = _
  rw [hi, hv, one_pow, one_mul, one_mul, one_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- An isometry over the parameters sends every point of the plane to exactly one point. -/
theorem existsUnique_sends (p : Hom M S) (g : PlaneIsometry S V)
    (hW : W ≤ Opens.comap p.toContinuousMap V) (m : PlanePoint M W) : ∃! m', g.Sends p hW m m' :=
  ⟨_, rfl, fun _ h => h⟩

/-- The product of two isometries over the parameters sends a point where the second sends the image
under the first. -/
theorem sends_mul_iff (p : Hom M S) (g h : PlaneIsometry S V)
    (hW : W ≤ Opens.comap p.toContinuousMap V) {m m'' : PlanePoint M W} :
    (g.mul h).Sends p hW m m'' ↔ ∃ m', h.Sends p hW m m' ∧ g.Sends p hW m' m'' := by
  have e : ((g.mul h).along p hW).act m = (g.along p hW).act ((h.along p hW).act m) :=
    (congrArg (PlaneIsometry.act · m) (PlaneIsometry.along_mul p hW g h)).trans
      (PlaneIsometry.mul_act _ _ _)
  rw [PlaneIsometry.sends_iff, e]
  exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h, h'⟩ => by rw [← h, h']⟩

/-- Every isometry has an inverse. -/
theorem exists_inverse (g : PlaneIsometry S V) : ∃ k : PlaneIsometry S V,
    ∀ {M : CSManifold.{u}} (p : Hom M S) {W : Opens M.space}
      (hW : W ≤ Opens.comap p.toContinuousMap V) {m m' : PlanePoint M W},
      k.Sends p hW m' m ↔ g.Sends p hW m m' := by
  refine ⟨g⁻¹, fun p W hW m m' => ?_⟩
  rw [PlaneIsometry.sends_iff, PlaneIsometry.sends_iff, PlaneIsometry.along_inv]
  constructor <;> rintro rfl <;> rw [← PlaneIsometry.mul_act]
  · rw [mul_inv_cancel, PlaneIsometry.one_act]
  · rw [inv_mul_cancel, PlaneIsometry.one_act]

/-- Every point of the plane gives exactly one translation. -/
theorem existsUnique_translation (a : PlanePoint S V) :
    ∃! g : PlaneIsometry S V, g.spin = 1 ∧ g.shift = a :=
  ⟨a.translation, ⟨rfl, rfl⟩, fun _ h => PlaneIsometry.ext h.2 h.1⟩

/-- A translation adds its point to the points of the plane, with the odd term in `z̄`. -/
theorem sends_iff_of_spin_eq_one (p : Hom M S) {g : PlaneIsometry S V} (hg : g.spin = 1)
    (hW : W ≤ Opens.comap p.toContinuousMap V) {m m' : PlanePoint M W} :
    g.Sends p hW m m' ↔ m'.z = ((g.shift.pullback p).restrict hW).z + m.z ∧
      m'.zbar = ((g.shift.pullback p).restrict hW).zbar + m.zbar +
        ((g.shift.pullback p).restrict hW).θ * m.θ ∧
      m'.θ = ((g.shift.pullback p).restrict hW).θ + m.θ := by
  let r := ((M.restrict hW).comp (p.pullback V)).toAlgHom
  have h : r g.spin = 1 ∧ r ↑g.spin⁻¹ = 1 := by
    rw [hg, inv_one, Units.val_one, map_one]
    exact ⟨rfl, rfl⟩
  refine PlanePoint.ext_iff.trans ?_
  change m'.z = r g.shift.z + r g.spin ^ 2 * m.z ∧ m'.zbar = r g.shift.zbar +
    r ↑g.spin⁻¹ ^ 2 * m.zbar + r g.shift.θ * (r ↑g.spin⁻¹ * m.θ) ∧
      m'.θ = r g.shift.θ + r ↑g.spin⁻¹ * m.θ ↔ _
  rw [h.1, h.2, one_pow, one_mul, one_mul, one_mul]
  rfl

/-- Every complex number `v` of modulus one gives a rotation, which turns `z` by `v²`, `z̄` by `v⁻²`
and `θ` by `v⁻¹`. -/
theorem exists_rotation (v : Circle) : ∃ g : PlaneIsometry S V, ∀ m : PlanePoint S V,
    (g.act m).z = (v : ℂ) ^ 2 • m.z ∧ (g.act m).zbar = ((v⁻¹ : Circle) : ℂ) ^ 2 • m.zbar ∧
      (g.act m).θ = ((v⁻¹ : Circle) : ℂ) • m.θ :=
  ⟨.rotation V v, fun m => PlanePoint.ext_iff.1
    (PlaneIsometry.sends_id_iff.1 (PlaneIsometry.sends_rotation (.id S) le_rfl v m)).symm⟩

/-- Translations by odd points need not commute. -/
theorem exists_mul_ne : ∃ g h : PlaneIsometry (superDomain 0 2 ⊤) ⊤,
    g.spin = 1 ∧ h.spin = 1 ∧ g.mul h ≠ h.mul g := by
  let a : Fin 2 → PlaneIsometry (superDomain 0 2 ⊤) ⊤ := fun i =>
    (PlanePoint.odd (oddCoord i) (parity_oddCoord i)).translation
  have h : ∀ i j, ((a i).mul (a j)).shift.zbar = oddCoord i * oddCoord j := fun i j =>
    (mul_shift (h := a j) rfl).2.1.trans (by
      change 0 + 0 + _ = _
      rw [add_zero, zero_add]
      rfl)
  refine ⟨a 0, a 1, rfl, rfl, fun e => ?_⟩
  have e' := congrArg (fun g => g.shift.zbar) e
  rw [h, h, oddCoord_mul_comm] at e'
  exact oddCoord_mul_ne_zero (W := ⊤) ⟨0, trivial⟩ (by decide) (eq_zero_of_eq_neg e'.symm)

/-- The element `-1` of `Spin(2)` acts like the flip, by the parity of functions. -/
theorem exists_flip : ∃ g : PlaneIsometry S V, (g.spin : S.functions V) = -1 ∧
    ∀ {M : CSManifold.{u}} (p : Hom M S) {W : Opens M.space}
      (hW : W ≤ Opens.comap p.toContinuousMap V) {m m' : PlanePoint M W},
      g.Sends p hW m m' ↔ m'.z = (M.functions W).parity m.z ∧
        m'.zbar = (M.functions W).parity m.zbar ∧ m'.θ = (M.functions W).parity m.θ := by
  obtain ⟨g, hg, hg'⟩ : ∃ g : PlaneIsometry S V, g.spin = -1 ∧ g.shift = .origin :=
    ⟨{ shift := .origin
       spin := -1
       parity_spin := by rw [Units.val_neg, Units.val_one, map_neg, map_one]
       norm_spin := fun x hx => ⟨-1, by rw [norm_neg, norm_one], by
        obtain ⟨φ, hφ⟩ := S.exists_value hx
        rw [hφ, Units.val_neg, Units.val_one, map_neg, map_one]⟩ }, rfl, rfl⟩
  refine ⟨g, by rw [hg, Units.val_neg, Units.val_one], fun {M} p {W} hW m m' => ?_⟩
  let r := ((M.restrict hW).comp (p.pullback V)).toAlgHom
  have hi : g.spin⁻¹ = -1 := by
    rw [hg]
    exact inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, one_mul])
  have h1 : r g.spin = -1 ∧ r ↑g.spin⁻¹ = -1 := by
    rw [hi, hg, Units.val_neg, Units.val_one, map_neg, map_one]
    exact ⟨rfl, rfl⟩
  have h0 : r g.shift.z = 0 ∧ r g.shift.zbar = 0 ∧ r g.shift.θ = 0 := by
    rw [hg']
    exact ⟨map_zero r, map_zero r, map_zero r⟩
  refine PlanePoint.ext_iff.trans ?_
  change m'.z = r g.shift.z + r g.spin ^ 2 * m.z ∧ m'.zbar = r g.shift.zbar +
    r ↑g.spin⁻¹ ^ 2 * m.zbar + r g.shift.θ * (r ↑g.spin⁻¹ * m.θ) ∧
      m'.θ = r g.shift.θ + r ↑g.spin⁻¹ * m.θ ↔ _
  rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2, m.parity_z, m.parity_zbar, m.parity_θ, neg_one_sq]
  simp only [zero_add, one_mul, zero_mul, add_zero, neg_mul]

/-- On values an isometry is a rotation followed by a translation. -/
theorem exists_hasValue (p : Hom M S) {g : PlaneIsometry S V}
    (hW : W ≤ Opens.comap p.toContinuousMap V) {x : M.space} (hx : x ∈ W) :
    ∃ a u : ℂ, ‖u‖ = 1 ∧ ∀ {m m' : PlanePoint M W} {c : ℂ}, g.Sends p hW m m' →
      M.HasValue m.z x c → M.HasValue m'.z x (a + u * c) := by
  obtain ⟨a, ha, -⟩ := g.shift.conj (p x) (hW hx)
  obtain ⟨v, hv, hv'⟩ := g.norm_spin (p x) (hW hx)
  exact ⟨a, v ^ 2, by rw [norm_pow, hv, one_pow], fun h hc => h.hasValue hx ha hv' hc⟩

end Group

section Charts

/-- Near a point, charts that differ by an isometry form an equivalence class. -/
theorem equivalence_isometricAt (p : Hom M S) (y : M.space) : Equivalence
    fun c c' : {c : PlaneChart M // y ∈ c.domain} => PlaneChart.IsometricAt p c.1 c'.1 y where
  refl c := ⟨⊤, 1, c.1.domain, le_rfl, le_rfl, fun _ _ => trivial, c.2, PlaneIsometry.sends_iff.2
    ((congrArg (PlaneIsometry.act · _) (PlaneIsometry.along_one _ _)).trans
      (PlaneIsometry.one_act _)).symm⟩
  symm := .symm
  trans := .trans

/-- Charts that differ by an isometry measure the same distances on the fibres. -/
theorem exists_dist_eq {p : Hom M S} {c c' : PlaneChart M} {y : M.space}
    (h : PlaneChart.IsometricAt p c c' y) : ∃ W : Opens M.space, y ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W,
      p a = p b → ∀ {z w z' w' : ℂ}, M.HasValue c.coords.z a z → M.HasValue c.coords.z b w →
        M.HasValue c'.coords.z a z' → M.HasValue c'.coords.z b w' → dist z' w' = dist z w := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  refine ⟨W, hy, fun a ha b hb hab z w z' w' hz hw hz' hw' => ?_⟩
  obtain ⟨t, ht, -⟩ := g.shift.conj (p a) (hV ha)
  obtain ⟨v, hv, hv'⟩ := g.norm_spin (p a) (hV ha)
  have h₁ := e.hasValue ha ht hv' (hz.restrict hc ha)
  have h₂ := e.hasValue hb (hab ▸ ht) (hab ▸ hv') (hw.restrict hc hb)
  rw [(hz'.restrict hc' ha).unique ha h₁, (hw'.restrict hc' hb).unique hb h₂, dist_add_left,
    dist_eq_norm, ← mul_sub, norm_mul, norm_pow, hv, one_pow, one_mul, dist_eq_norm]

end Charts

section Families

/-- The parameter and the value of `z` identify the domain of a chart with an open set. -/
theorem exists_isOpenEmbedding {M S : CSManifold.{0}} {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) : ∃ f : c.domain → S.space × ℂ, Topology.IsOpenEmbedding f ∧
      ∀ y w, M.HasValue c.coords.z y.1 w → f y = (p y.1, w) :=
  ⟨c.position p, hc.isOpenEmbedding_position, fun y _ => c.position_eq y⟩

variable {S : CSManifold.{0}} (Y : EuclideanFamily S)

/-- The total space of a family of surfaces has two even dimensions and one odd dimension more than
the space of parameters. -/
theorem exists_trivialization (y : Y.total.space) :
    ∃ t : Y.total.Trivialization (S.evenDim + 2) (S.oddDim + 1), y ∈ t.domain := by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  obtain ⟨t, ht⟩ := S.locallyTrivial (Y.proj y)
  obtain ⟨D, hD, g, hg, -, -⟩ := (Y.isOpenEmbedding c hc).exists_model t
  obtain ⟨x, rfl⟩ : y ∈ range g := hg.isOpenEmbedding.2.ge ⟨hy, ht⟩
  exact hg.exists_trivialization x

/-- An ordinary manifold is not the total space of a family. -/
theorem oddDim_ne_zero (y : Y.total.space) : Y.total.oddDim ≠ 0 := fun h => by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  refine (Y.isOpenEmbedding c hc).restrict_ne_zero le_rfl hy ?_
  have : IsEmpty (Fin Y.total.oddDim) := by
    rw [h]
    infer_instance
  have e : c.coords.θ = -c.coords.θ := Y.total.ext_eval fun t x hx hxU => by
    rw [← c.coords.parity_θ, t.eval_parity, eq_algebraMap (t.eval hx hxU c.coords.θ)]
    exact (AlgHom.commutes CliffordAlgebra.involute _).symm
  rw [eq_zero_of_eq_neg e]
  exact map_zero _

/-- The projection to the parameters is an open map. -/
theorem isOpenMap_proj : IsOpenMap Y.proj :=
  Y.isOpenMap_proj

/-- Two charts of a family measure, near each point, the same distances on the fibres. -/
theorem exists_chart_dist_eq {c c' : PlaneChart Y.total} (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas)
    {y : Y.total.space} (hy : y ∈ c.domain) (hy' : y ∈ c'.domain) :
    ∃ W : Opens Y.total.space, y ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, Y.proj a = Y.proj b →
      ∀ {z w z' w' : ℂ}, Y.total.HasValue c.coords.z a z → Y.total.HasValue c.coords.z b w →
        Y.total.HasValue c'.coords.z a z' → Y.total.HasValue c'.coords.z b w' →
          dist z' w' = dist z w :=
  exists_dist_eq (Y.isometricAt c hc c' hc' y hy hy')

/-- Two charts that meet in connected fibres differ by exactly one isometry over the image of the
intersection. -/
theorem existsUnique_transition {c c' : PlaneChart Y.total} (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas)
    {V : Opens S.space} (hV : Y.proj '' (c.domain ⊓ c'.domain : Opens Y.total.space) = V)
    (h : ∀ s, IsPreconnected {y | y ∈ c.domain ⊓ c'.domain ∧ Y.proj y = s}) :
    ∃! g : PlaneIsometry S V, ∃ h, g.Sends Y.proj h (c.coords.restrict inf_le_left)
      (c'.coords.restrict inf_le_right) := by
  have hUV : c.domain ⊓ c'.domain ≤ Opens.comap Y.proj.toContinuousMap V := fun y hy =>
    hV.le ⟨y, hy, rfl⟩
  refine (existsUnique_congr fun g => ?_).1 ((Y.isOpenEmbedding c hc).existsUnique_isometry
    (c' := c') inf_le_left hUV (fun s hs => ⟨hV.ge hs, h s⟩) fun y hy =>
      Y.isometricAt c hc c' hc' y hy.1 hy.2)
  exact ⟨fun ⟨_, h⟩ => ⟨hUV, h⟩, fun ⟨_, h⟩ => ⟨inf_le_right, h⟩⟩

/-- An open subset of the total space is a family, and its inclusion is an isometry. -/
theorem exists_sub (U : Opens Y.total.space) : ∃ (Y' : EuclideanFamily S)
    (φ : EuclideanFamily.Isometry (.id S) Y' Y), Topology.IsOpenEmbedding φ.map ∧
      range φ.map = U :=
  ⟨Y.sub U, Y.subIncl U, U.isOpenEmbedding', Subtype.range_coe⟩

end Families

variable {p : ℕ} (q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p)))

/-- The product of the superdomain `V^{p|q}` with the plane, with the chart `(z, z̄, θ)`. -/
def plane : EuclideanFamily (superDomain p q V) :=
  wholeFamily {⊤} fun _ => ⟨⊤, rfl, trivial⟩

variable {q V}

theorem isConnected_fibre (s : V) :
    IsConnected {y | y ∈ (⊤ : Opens (wholePlane q V).space) ∧ wholeProj q V y = s} := by
  let f : ℂ → (wholePlane q V).space := fun w =>
    (⟨(splitPlane p).symm (s.1, w), symm_mem_joinOpens s.2⟩ : joinOpens (wholeOpens V))
  have hf : Continuous f := by fun_prop
  have h : {y | y ∈ (⊤ : Opens (wholePlane q V).space) ∧ wholeProj q V y = s} = range f := by
    ext y
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨(splitPlane p y.1).2, Subtype.ext ((splitPlane p).symm_apply_apply y.1)⟩
    · rintro ⟨w, rfl⟩
      exact ⟨trivial, Subtype.ext (congrArg Prod.fst ((splitPlane p).apply_symm_apply _))⟩
  rw [h]
  exact isConnected_range hf

/-- The isometries of `V^{p|q} × 𝔼^{2|1}` over `V^{p|q}` are the points of the isometry group over
`V^{p|q}`. -/
theorem exists_isometry_equiv : ∃ e : PlaneIsometry (superDomain p q V) ⊤ ≃
    EuclideanFamily.Isometry (.id _) (plane q V) (plane q V), ∀ g : PlaneIsometry _ ⊤,
      g.Sends (wholeProj q V) (fun _ _ => trivial) (standardPoint q _)
        ((standardPoint q _).comp (e g).map) := by
  let P : EuclideanFamily.Isometry (.id _) (plane q V) (plane q V) →
    PlanePoint (wholePlane q V) ⊤ := fun φ => (standardPoint q _).comp φ.map
  let a : PlaneIsometry (superDomain p q V) ⊤ → PlanePoint (wholePlane q V) ⊤ := fun g =>
    (g.along (wholeProj q V) (V := ⊤) (W := ⊤) fun _ _ => trivial).act (standardPoint q _)
  have hP : Function.Injective P := fun φ ψ h => EuclideanFamily.Isometry.ext
    (hom_ext_whole (φ.proj_comp.trans ψ.proj_comp.symm) h)
  have hr : ∀ m : PlanePoint (wholePlane q V) ⊤, m.restrict le_top = m := PlanePoint.restrict_refl
  have hex : ∀ g, ∃ φ, P φ = a g := fun g => by
    obtain ⟨h, h'⟩ := toWhole_spec (wholeProj q V) (a g)
    have key : ∀ y, PlaneChart.IsometricAt (wholeProj q V) (smallChart ⊤)
        ((smallChart ⊤).pullback (toWhole (wholeProj q V) (a g))) y := fun y => by
      refine ⟨⊤, g, ⊤, le_top, fun _ _ => trivial, fun _ _ => trivial, trivial,
        PlaneIsometry.sends_iff.2 ?_⟩
      exact ((standardPoint q _).restrict_pullback_restrict _).trans ((hr _).trans
        (h'.trans (congrArg (PlaneIsometry.act _) ((hr _).trans (hr _)).symm)))
    exact ⟨⟨toWhole (wholeProj q V) (a g), h, by
      rintro _ ⟨_, rfl, rfl⟩ _ ⟨_, rfl, rfl⟩ y - -
      exact key y⟩, h'⟩
  have hun : ∀ φ, ∃! g, P φ = a g := fun φ => by
    refine (existsUnique_congr fun g => ?_).1 ((isOpenEmbedding_smallChart ⊤).existsUnique_isometry
      le_rfl (V := ⊤) (fun _ _ => trivial) (fun s _ => isConnected_fibre s) fun y hy =>
        φ.isometricAt _ ⟨⊤, rfl, rfl⟩ _ ⟨⊤, rfl, rfl⟩ y hy trivial)
    exact (exists_prop_of_true fun _ _ => trivial).trans (PlaneIsometry.sends_iff.trans
      (iff_of_eq (congrArg₂ (· = ·)
        (((standardPoint q _).restrict_pullback_restrict _).trans (hr _))
        (congrArg (PlaneIsometry.act _) ((hr _).trans (hr _))))))
  choose e he using hex
  refine ⟨Equiv.ofBijective e ((Function.bijective_iff_existsUnique _).2 fun φ => ?_), fun g =>
    PlaneIsometry.sends_iff.2 (he g)⟩
  exact (existsUnique_congr fun g => by rw [← he g, hP.eq_iff, eq_comm]).1 (hun φ)

section Isometries

/-- Near each point an isometry preserves the distances on the fibres. -/
theorem exists_map_dist_eq {S' S : CSManifold.{u}} {f : Hom S' S} {Y' : EuclideanFamily S'}
    {Y : EuclideanFamily S} (φ : EuclideanFamily.Isometry f Y' Y) {c' : PlaneChart Y'.total}
    (hc' : c' ∈ Y'.atlas) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) {y : Y'.total.space}
    (hy : y ∈ c'.domain) (hy' : φ.map y ∈ c.domain) :
    ∃ W : Opens Y'.total.space, y ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, Y'.proj a = Y'.proj b →
      ∀ {z w z' w' : ℂ}, Y'.total.HasValue c'.coords.z a z → Y'.total.HasValue c'.coords.z b w →
        Y.total.HasValue c.coords.z (φ.map a) z' → Y.total.HasValue c.coords.z (φ.map b) w' →
          dist z' w' = dist z w := by
  obtain ⟨W, hyW, h⟩ := exists_dist_eq (φ.isometricAt c' hc' c hc y hy hy')
  exact ⟨W, hyW, fun a ha b hb hab _ _ _ _ hz hw hz' hw' =>
    h a ha b hb hab hz hw (hz'.pullback φ.map) (hw'.pullback φ.map)⟩

/-- On a chart with connected fibres an isometry is exactly one isometry of the plane. -/
theorem existsUnique_sends_map {S' S : CSManifold.{0}} {f : Hom S' S} {Y' : EuclideanFamily S'}
    {Y : EuclideanFamily S} (φ : EuclideanFamily.Isometry f Y' Y) {c' : PlaneChart Y'.total}
    (hc' : c' ∈ Y'.atlas) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas)
    (hφ : c'.domain ≤ Opens.comap φ.map.toContinuousMap c.domain) {V : Opens S'.space}
    (hV : Y'.proj '' c'.domain = V)
    (h : ∀ s, IsPreconnected {y | y ∈ c'.domain ∧ Y'.proj y = s}) :
    ∃! g : PlaneIsometry S' V, ∃ h, g.Sends Y'.proj h c'.coords
      ((c.coords.pullback φ.map).restrict hφ) := by
  have hV' : c'.domain ≤ Opens.comap Y'.proj.toContinuousMap V := fun y hy => hV.le ⟨y, hy, rfl⟩
  refine (existsUnique_congr fun g => ?_).1 ((Y'.isOpenEmbedding c' hc').existsUnique_isometry
    (c' := c.pullback φ.map) le_rfl hV' (fun s hs => ⟨hV.ge hs, h s⟩) fun y hy =>
      φ.isometricAt c' hc' c hc y hy (hφ hy))
  rw [PlanePoint.restrict_refl]
  exact ⟨fun ⟨_, h⟩ => ⟨hV', h⟩, fun ⟨_, h⟩ => ⟨hφ, h⟩⟩

/-- The composite of two isometries is an isometry. -/
theorem exists_isometry_comp {S'' S' S : CSManifold.{u}} {f : Hom S' S} {f' : Hom S'' S'}
    {Y'' : EuclideanFamily S''} {Y' : EuclideanFamily S'} {Y : EuclideanFamily S}
    (φ : EuclideanFamily.Isometry f Y' Y) (ψ : EuclideanFamily.Isometry f' Y'' Y') :
    ∃ χ : EuclideanFamily.Isometry (f.comp f') Y'' Y, χ.map = φ.map.comp ψ.map :=
  ⟨φ.comp ψ, rfl⟩

/-- The flip, which changes the sign of odd functions, is an isometry of each family over the flip
of the parameters. -/
theorem exists_isometry_flip {S : CSManifold.{u}} (Y : EuclideanFamily S) :
    ∃ φ : EuclideanFamily.Isometry S.flip Y Y, φ.map = Y.total.flip :=
  ⟨Y.flip, rfl⟩

/-- An isometry over the identity of the parameters is a local homeomorphism. -/
theorem isLocalHomeomorph {S : CSManifold.{0}} {Y' Y : EuclideanFamily S}
    (φ : EuclideanFamily.Isometry (.id S) Y' Y) : IsLocalHomeomorph φ.map :=
  φ.isLocalHomeomorph

/-- An isometry need not be injective: the plane covers the cylinder. -/
theorem exists_covering : ∃ φ : EuclideanFamily.Isometry (.id _) (plane q V)
    (SuperCylinder.cylinderFamily V q), Function.Surjective φ.map ∧
      ∀ y, ∃ y' ≠ y, φ.map y' = φ.map y :=
  ⟨SuperCylinder.covering q, SuperCylinder.surjective_coverMap q,
    SuperCylinder.exists_coverMap_eq q⟩

/-- The map `z ↦ 2z` is no isometry of the plane. -/
theorem map_z_ne [Nonempty V] (φ : EuclideanFamily.Isometry (.id _) (plane q V) (plane q V)) :
    ((standardPoint q _).comp φ.map).z ≠ (2 : ℂ) • (standardPoint q _).z := fun h => by
  obtain ⟨e, he⟩ := exists_isometry_equiv (q := q) (V := V)
  obtain ⟨g, rfl⟩ := e.surjective φ
  obtain ⟨s⟩ := ‹Nonempty V›
  obtain ⟨a, ha, -⟩ := g.shift.conj s trivial
  obtain ⟨v, hv, hv'⟩ := g.norm_spin s trivial
  have key : ∀ w : ℂ, 2 * w = a + v ^ 2 * w := fun w => by
    let x : (wholePlane q V).space :=
      (⟨(splitPlane p).symm (s.1, w), symm_mem_joinOpens s.2⟩ : joinOpens (wholeOpens V))
    have hx := Prod.ext_iff.1 ((splitPlane p).apply_symm_apply (s.1, w))
    have hs : wholeProj q V x = s := Subtype.ext hx.1
    have hz : (wholePlane q V).HasValue (standardPoint q _).z x w := by
      have := hasValue_zCoord (q := q) x
      rwa [show (splitPlane p x.1).2 = w from hx.2] at this
    have h₁ := (he g).hasValue (x := x) trivial (hs.symm ▸ ha) (hs.symm ▸ hv') hz
    exact (hz.smul (U := ⊤) trivial 2).unique (U := ⊤) trivial ((congrArg (fun b =>
      (wholePlane q V).HasValue (U := ⊤) b x (a + v ^ 2 * w)) h).mp h₁)
  have h0 := key 0
  have h1 := key 1
  rw [mul_zero, mul_zero, add_zero] at h0
  rw [← h0, zero_add, mul_one, mul_one] at h1
  have := congrArg norm h1
  rw [norm_pow, hv] at this
  norm_num at this

end Isometries

end FurtherTheory.SuperPlaneTests

end

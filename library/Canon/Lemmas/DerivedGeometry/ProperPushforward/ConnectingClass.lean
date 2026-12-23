import Canon.Lemmas.DerivedGeometry.DG.ConnectingEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ConormalBaseChange

/-!
# Connecting classes along maps of pairs

For a map of pairs `f : X ⟶ Y`, a cycle `m` of degree zero of the module of `X` and a cycle `g`
of degree zero of its algebra that kills the class of `m` and whose image is a boundary, the
connecting elements `f w - a • f m` represent one class of degree one of the module of `Y`.  It is
additive and semilinear in `g`, natural in triangles of edges, and when the extension of `f` to
the base change is a quasi-isomorphism it identifies the first homology of the module of `Y` with
the conormal module of the kernel on homology in degree zero.

## Main definitions and results

* `DerivedGeometry.SemifreePair.IsConnecting`: the relation.
* `DerivedGeometry.SemifreePair.IsConnecting.sub_mem_boundaries`: uniqueness;
* `DerivedGeometry.SemifreePair.IsConnecting.of_edge`: invariance under edges of maps;
* `DerivedGeometry.SemifreePair.IsConnecting.mem_boundaries_of_mem_sq`;
* `DerivedGeometry.SemifreePair.exists_isConnecting_of_quasiIso`,
  `DerivedGeometry.SemifreePair.IsConnecting.mem_sq_of_mem_boundaries`: along a base change.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject SimplicialCategory SSet InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] {W X Y Z : SemifreePair k}

/-- The element `z` represents the connecting class of the scalar `g` and the element `m` along
`f`. -/
def IsConnecting (f : X ⟶ Y) (m : X.module.toDGModule.carrier) (g : X.alg.1.obj.carrier)
    (z : Y.module.toDGModule.carrier) : Prop :=
  ∃ w ∈ X.module.toDGModule.deg 1, X.module.toDGModule.d w = g • m ∧
    ∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f).hom.toAlgHom g ∧
      z - (DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m) ∈
        Y.module.toDGModule.boundaries 1

/-- A scalar that kills the class and whose image is a boundary has a connecting element. -/
theorem exists_isConnecting (f : X ⟶ Y) {m : X.module.toDGModule.carrier}
    {g : X.alg.1.obj.carrier} (hgm : g • m ∈ X.module.toDGModule.boundaries 0)
    (hg : ∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f).hom.toAlgHom g) :
    ∃ z, IsConnecting f m g z := by
  obtain ⟨w, hw, hdw⟩ := hgm
  obtain ⟨a, ha, hda⟩ := hg
  exact ⟨_, w, by simpa using hw, hdw, a, ha, hda, by rw [sub_self]; exact zero_mem _⟩

namespace IsConnecting

variable {f : X ⟶ Y} {m : X.module.toDGModule.carrier} {g g' : X.alg.1.obj.carrier}
  {z z' : Y.module.toDGModule.carrier}

/-- A connecting element is a cycle. -/
theorem mem_cycles (h : IsConnecting f m g z) (hm : m ∈ X.module.toDGModule.cycles 0) :
    z ∈ Y.module.toDGModule.cycles 1 := by
  obtain ⟨w, hw, hdw, a, ha, hda, hz⟩ := h
  have hconn : DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m ∈
      Y.module.toDGModule.cycles 1 := by
    have h1 : DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m ∈
        Y.module.toDGModule.deg 1 := sub_mem (DGModuleOver.Hom.apply_mem f hw)
      (by simpa using Y.module.toDGModule.smul_mem ha (DGModuleOver.Hom.apply_mem f hm.1))
    refine ⟨h1, ?_⟩
    show Y.module.toDGModule.d _ = 0
    rw [map_sub, ← DGModuleOver.Hom.apply_d f w, hdw, DGModuleOver.Hom.apply_smul,
      Y.module.toDGModule.d_smul _ ha, hda, ← DGModuleOver.Hom.apply_d f m, hm.2,
      show DGModuleOver.Hom.apply f 0 = 0 from map_zero f.map.toLinearMap, smul_zero, smul_zero,
      add_zero]
    exact sub_self _
  exact sub_add_cancel z _ ▸
    add_mem (Y.module.toDGModule.boundaries_le_cycles 1 hz) hconn

/-- Connecting elements add. -/
theorem add (h : IsConnecting f m g z) (h' : IsConnecting f m g' z') :
    IsConnecting f m (g + g') (z + z') := by
  obtain ⟨w, hw, hdw, a, ha, hda, hz⟩ := h
  obtain ⟨w', hw', hdw', a', ha', hda', hz'⟩ := h'
  refine ⟨w + w', add_mem hw hw', by rw [map_add, hdw, hdw', add_smul], a + a', add_mem ha ha',
    by rw [map_add, hda, hda', map_add], ?_⟩
  have key : ∀ p q r s t u : Y.module.toDGModule.carrier,
      p + q - (r + s - (t + u)) = (p - (r - t)) + (q - (s - u)) := fun p q r s t u => by abel
  rw [DGModuleOver.Hom.apply_add, add_smul, key]
  exact add_mem hz hz'

/-- Connecting elements are semilinear in the scalar. -/
theorem smul (h : IsConnecting f m g z) {r : X.alg.1.obj.carrier}
    (hr : r ∈ CommDGAlgCat.zeroCycles X.alg.1) :
    IsConnecting f m (r * g) ((algMap f).hom.toAlgHom r • z) := by
  obtain ⟨w, hw, hdw, a, ha, hda, y, hy, hdy⟩ := h
  let φ := (algMap f).hom
  have hr' : φ.toAlgHom r ∈ Y.alg.1.obj.deg 0 := φ.map_mem hr.1
  have hdr : Y.alg.1.obj.d (φ.toAlgHom r) = 0 := by rw [← φ.map_d, hr.2, map_zero]
  refine ⟨r • w, by simpa using X.module.toDGModule.smul_mem hr.1 hw,
    ?_, φ.toAlgHom r * a, by simpa using SetLike.mul_mem_graded hr' ha, ?_,
    φ.toAlgHom r • y, by simpa using Y.module.toDGModule.smul_mem hr' hy, ?_⟩
  · rw [X.module.toDGModule.d_smul _ hr.1, hr.2, hdw, zero_smul, zero_add, Int.negOnePow_zero,
      Units.val_one, one_smul, mul_smul]
  · rw [Y.alg.1.obj.d_mul _ hr', hdr, hda, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one,
      one_smul, map_mul]
  · rw [Y.module.toDGModule.d_smul _ hr', hdr, hdy, zero_smul, zero_add, Int.negOnePow_zero,
      Units.val_one, one_smul, DGModuleOver.Hom.apply_smul, smul_sub, smul_sub, mul_smul]
    rfl

/-- Connecting elements are homologous, if the module of the source and the algebra of the target
have no homology in degree one. -/
theorem sub_mem_boundaries (h : IsConnecting f m g z) (h' : IsConnecting f m g z')
    (hm : m ∈ X.module.toDGModule.cycles 0)
    (hX : X.module.toDGModule.HomologyVanishes 1)
    (hY : ∀ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = 0 →
      ∃ c ∈ Y.alg.1.obj.deg 2, Y.alg.1.obj.d c = b) :
    z - z' ∈ Y.module.toDGModule.boundaries 1 := by
  obtain ⟨w, hw, hdw, a, ha, hda, hz⟩ := h
  obtain ⟨w', hw', hdw', a', ha', hda', hz'⟩ := h'
  have hww : w - w' ∈ X.module.toDGModule.deg 1 := sub_mem hw hw'
  obtain ⟨v, hv, hdv⟩ := hX (x := w - w') ⟨hww, (map_sub X.module.toDGModule.d w w').trans
    ((congrArg₂ (· - ·) hdw hdw').trans (sub_self _))⟩
  obtain ⟨c, hc, hdc⟩ := hY (a - a') (sub_mem ha ha') (by rw [map_sub, hda, hda', sub_self])
  have h₁ : DGModuleOver.Hom.apply f (w - w') ∈ Y.module.toDGModule.boundaries 1 :=
    ⟨DGModuleOver.Hom.apply f v, DGModuleOver.Hom.apply_mem f hv,
      (DGModuleOver.Hom.apply_d f v).symm.trans (congrArg _ hdv)⟩
  have h₂ : (a - a') • DGModuleOver.Hom.apply f m ∈ Y.module.toDGModule.boundaries 1 :=
    ⟨c • DGModuleOver.Hom.apply f m,
      by simpa using Y.module.toDGModule.smul_mem hc (DGModuleOver.Hom.apply_mem f hm.1), by
      rw [Y.module.toDGModule.d_smul _ hc, hdc, ← DGModuleOver.Hom.apply_d f m, hm.2,
        show DGModuleOver.Hom.apply f 0 = 0 from map_zero f.map.toLinearMap, smul_zero, smul_zero,
        add_zero]⟩
  have e : DGModuleOver.Hom.apply f (w - w') =
      DGModuleOver.Hom.apply f w - DGModuleOver.Hom.apply f w' := map_sub f.map.toLinearMap w w'
  rw [e] at h₁
  rw [sub_smul] at h₂
  have key : ∀ p q r s t u : Y.module.toDGModule.carrier,
      p - q = (p - (r - t)) - (q - (s - u)) + ((r - s) - (t - u)) := fun p q r s t u => by abel
  rw [key z z' (DGModuleOver.Hom.apply f w) (DGModuleOver.Hom.apply f w')
    (a • DGModuleOver.Hom.apply f m) (a' • DGModuleOver.Hom.apply f m)]
  exact add_mem (sub_mem hz hz') (sub_mem h₁ h₂)

/-- A homologous cycle has the same connecting elements. -/
theorem of_homologous (h : IsConnecting f m g z) (hg : g ∈ CommDGAlgCat.zeroCycles X.alg.1)
    {m' : X.module.toDGModule.carrier} (hm' : m' - m ∈ X.module.toDGModule.boundaries 0) :
    IsConnecting f m' g z := by
  obtain ⟨w, hw, hdw, a, ha, hda, hz⟩ := h
  obtain ⟨v, hv, hdv⟩ := hm'
  have hv' : v ∈ X.module.toDGModule.deg 1 := by simpa using hv
  refine ⟨w + g • v, add_mem hw (by simpa using X.module.toDGModule.smul_mem hg.1 hv'), ?_,
    a, ha, hda, ?_⟩
  · rw [map_add, X.module.toDGModule.d_smul _ hg.1, hg.2, hdw, hdv, zero_smul, zero_add,
      Int.negOnePow_zero, Units.val_one, one_smul, smul_sub]
    exact add_sub_cancel _ _
  have hb : (algMap f).hom.toAlgHom g • DGModuleOver.Hom.apply f v -
      a • (DGModuleOver.Hom.apply f m' - DGModuleOver.Hom.apply f m) ∈
        Y.module.toDGModule.boundaries 1 := by
    refine ⟨a • DGModuleOver.Hom.apply f v,
      by simpa using Y.module.toDGModule.smul_mem ha (DGModuleOver.Hom.apply_mem f hv'), ?_⟩
    have hfd : Y.module.toDGModule.d (DGModuleOver.Hom.apply f v) =
        DGModuleOver.Hom.apply f m' - DGModuleOver.Hom.apply f m :=
      (DGModuleOver.Hom.apply_d f v).symm.trans
        ((congrArg (DGModuleOver.Hom.apply f) hdv).trans (map_sub f.map.toLinearMap m' m))
    rw [Y.module.toDGModule.d_smul _ ha, hda, hfd, Int.negOnePow_one, Units.val_neg, Units.val_one,
      neg_smul, one_smul]
    exact (sub_eq_add_neg _ _).symm
  have key : ∀ p r t u q : Y.module.toDGModule.carrier,
      p - (r + q - u) = (p - (r - t)) - (q - (u - t)) := fun p r t u q => by abel
  rw [DGModuleOver.Hom.apply_add, DGModuleOver.Hom.apply_smul,
    key z _ (a • DGModuleOver.Hom.apply f m), ← smul_sub]
  exact sub_mem hz hb

/-- A map carries connecting elements to connecting elements along the composite. -/
theorem comp (h : IsConnecting f m g z) (q : Y ⟶ Z) :
    IsConnecting (f ≫ q) m g (DGModuleOver.Hom.apply q z) := by
  obtain ⟨w, hw, hdw, a, ha, hda, v, hv, hdv⟩ := h
  refine ⟨w, hw, hdw, (algMap q).hom.toAlgHom a, (algMap q).hom.map_mem ha, ?_,
    DGModuleOver.Hom.apply q v, DGModuleOver.Hom.apply_mem q hv, ?_⟩
  · exact ((algMap q).hom.map_d a).symm.trans (congrArg (algMap q).hom.toAlgHom hda)
  refine (DGModuleOver.Hom.apply_d q v).symm.trans ((congrArg _ hdv).trans ?_)
  refine (map_sub q.map.toLinearMap _ _).trans (congrArg₂ (· - ·) rfl ?_)
  refine (map_sub q.map.toLinearMap _ _).trans (congrArg₂ (· - ·) rfl ?_)
  exact DGModuleOver.Hom.apply_smul q a _

/-- Connecting elements along a composite are connecting elements of the images. -/
theorem of_comp {p : W ⟶ X} {m₀ : W.module.toDGModule.carrier} {g₀ : W.alg.1.obj.carrier}
    (h : IsConnecting (p ≫ f) m₀ g₀ z) :
    IsConnecting f (DGModuleOver.Hom.apply p m₀) ((algMap p).hom.toAlgHom g₀) z := by
  obtain ⟨w, hw, hdw, a, ha, hda, hz⟩ := h
  exact ⟨DGModuleOver.Hom.apply p w, DGModuleOver.Hom.apply_mem p hw,
    (DGModuleOver.Hom.apply_d p w).symm.trans
      ((congrArg _ hdw).trans (DGModuleOver.Hom.apply_smul p _ _)), a, ha, hda, hz⟩

/-- **Connecting elements only depend on the class of the map up to edges of maps.** -/
theorem of_edge [Algebra ℚ k] {f' : X ⟶ Y}
    (h : IsConnecting f m g z) (e : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple) _⦋1⦌)
    (he : ((@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ 1 e =
          homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f) ∧
        (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ 0 e =
          homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f')) ∨
      ((@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ 1 e =
          homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f') ∧
        (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ 0 e =
          homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f)))
    (hY : ∀ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = 0 →
      ∃ c ∈ Y.alg.1.obj.deg 2, Y.alg.1.obj.d c = b)
    (hg : g ∈ CommDGAlgCat.zeroCycles X.alg.1) (hm : m ∈ X.module.toDGModule.cycles 0)
    (ha : ∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f').hom.toAlgHom g) :
    IsConnecting f' m g z := by
  obtain ⟨w, hw, hdw, a, haa, hda, hz⟩ := h
  obtain ⟨a', ha', hda'⟩ := ha
  refine ⟨w, hw, hdw, a', ha', hda', ?_⟩
  have key : ∀ p r t : Y.module.toDGModule.carrier, p - t = (p - r) - (t - r) :=
    fun p r t => by abel
  have key' : ∀ p r t : Y.module.toDGModule.carrier, p - t = (p - r) + (r - t) :=
    fun p r t => by abel
  rcases he with ⟨h₁, h₀⟩ | ⟨h₁, h₀⟩
  · rw [key z (DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m)]
    exact sub_mem hz (connecting_sub_mem_boundaries_of_edge e h₁ h₀ hY hg hm hw hdw haa hda ha'
      hda')
  · rw [key' z (DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m)]
    exact add_mem hz (connecting_sub_mem_boundaries_of_edge e h₁ h₀ hY hg hm hw hdw ha' hda' haa
      hda)

/-- The connecting element of a product of two scalars in the kernel is a boundary. -/
theorem zero_of_mul {g₁ g₂ : X.alg.1.obj.carrier} (hg₁ : g₁ ∈ CommDGAlgCat.zeroCycles X.alg.1)
    (hg₂ : g₂ ∈ CommDGAlgCat.zeroCycles X.alg.1)
    (h₁ : ∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f).hom.toAlgHom g₁)
    (h₂ : g₂ • m ∈ X.module.toDGModule.boundaries 0) : IsConnecting f m (g₁ * g₂) 0 := by
  obtain ⟨a, ha, hda⟩ := h₁
  obtain ⟨w, hw', hdw⟩ := h₂
  have hw : w ∈ X.module.toDGModule.deg 1 := by simpa using hw'
  let φ := (algMap f).hom
  have hg₂' : φ.toAlgHom g₂ ∈ Y.alg.1.obj.deg 0 := φ.map_mem hg₂.1
  refine ⟨g₁ • w, by simpa using X.module.toDGModule.smul_mem hg₁.1 hw, ?_,
    a * φ.toAlgHom g₂, by simpa using SetLike.mul_mem_graded ha hg₂', ?_,
    -(a • DGModuleOver.Hom.apply f w), neg_mem (by
      simpa using Y.module.toDGModule.smul_mem ha (DGModuleOver.Hom.apply_mem f hw)), ?_⟩
  · rw [X.module.toDGModule.d_smul _ hg₁.1, hg₁.2, hdw, zero_smul, zero_add, Int.negOnePow_zero,
      Units.val_one, one_smul, mul_smul]
  · rw [Y.alg.1.obj.d_mul _ ha, hda, ← φ.map_d, hg₂.2, map_zero, mul_zero, smul_zero, add_zero,
      map_mul]
  · rw [map_neg, Y.module.toDGModule.d_smul _ ha, hda, ← DGModuleOver.Hom.apply_d f w, hdw,
      DGModuleOver.Hom.apply_smul, DGModuleOver.Hom.apply_smul, Int.negOnePow_one, Units.val_neg,
      Units.val_one, neg_smul, one_smul, mul_smul, zero_sub, sub_eq_add_neg]
    rfl

/-- **Scalars in the square of the kernel have null connecting classes.** -/
theorem mem_boundaries_of_mem_sq (h : IsConnecting f m g z)
    (hg : g ∈ CommDGAlgCat.zeroCycles X.alg.1) (hm : m ∈ X.module.toDGModule.cycles 0)
    (hX : X.module.toDGModule.HomologyVanishes 1)
    (hY : ∀ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = 0 →
      ∃ c ∈ Y.alg.1.obj.deg 2, Y.alg.1.obj.d c = b)
    (hker : ∀ c ∈ CommDGAlgCat.zeroCycles X.alg.1,
      (∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f).hom.toAlgHom c) →
        c • m ∈ X.module.toDGModule.boundaries 0)
    (hsq : CommDGAlgCat.toZeroHomology X.alg.1 ⟨g, hg⟩ ∈
      RingHom.ker (CommDGAlgCat.zeroHomologyMap (algMap f)).toRingHom ^ 2) :
    z ∈ Y.module.toDGModule.boundaries 1 := by
  let π : CommDGAlgCat.zeroCycles X.alg.1 →ₐ[k] _ := CommDGAlgCat.toZeroHomology X.alg.1
  let I := RingHom.ker (CommDGAlgCat.zeroHomologyMap (algMap f)).toRingHom
  suffices hP : ∀ c ∈ I ^ 2, ∃ g₀ : CommDGAlgCat.zeroCycles X.alg.1,
      π g₀ = c ∧ IsConnecting f m g₀.1 0 by
    obtain ⟨g₀, hg₀, h₀⟩ := hP _ hsq
    obtain ⟨u, hu, hdu⟩ := Ideal.Quotient.eq.1 hg₀.symm
    have h' : IsConnecting f m (g - g₀.1) 0 := by
      refine ⟨u • m, by simpa using X.module.toDGModule.smul_mem hu hm.1, ?_,
        (algMap f).hom.toAlgHom u, (algMap f).hom.map_mem hu, ?_, ?_⟩
      · rw [X.module.toDGModule.d_smul _ hu, hm.2, smul_zero, smul_zero, add_zero]
        exact congrArg (· • m) hdu
      · exact ((algMap f).hom.map_d u).symm.trans (congrArg (algMap f).hom.toAlgHom hdu)
      · rw [DGModuleOver.Hom.apply_smul]
        exact (fun p => by rw [sub_self, sub_zero]; exact zero_mem _ :
          ∀ p : Y.module.toDGModule.carrier, 0 - (p - p) ∈ Y.module.toDGModule.boundaries 1) _
    have h'' := h'.add h₀
    rw [sub_add_cancel, add_zero] at h''
    simpa using h.sub_mem_boundaries h'' hm hX hY
  intro c hc
  rw [pow_two] at hc
  induction hc using Submodule.mul_induction_on' with
  | mem_mul_mem c₁ hc₁ c₂ hc₂ =>
    obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
    exact ⟨g₁ * g₂, map_mul π g₁ g₂, zero_of_mul g₁.2 g₂.2
      ((SemifreeModule.toZeroHomology_mem_ker_iff (algMap f) g₁).1 hc₁)
      (hker _ g₂.2 ((SemifreeModule.toZeroHomology_mem_ker_iff (algMap f) g₂).1 hc₂))⟩
  | add c₁ _ c₂ _ hc₁ hc₂ =>
    obtain ⟨g₁, hg₁, hh₁⟩ := hc₁
    obtain ⟨g₂, hg₂, hh₂⟩ := hc₂
    exact ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂], by simpa using hh₁.add hh₂⟩

end IsConnecting

variable {f : X ⟶ Y} {m : X.module.toDGModule.carrier}

/-- **Along a base change every class of degree one is a connecting class.** -/
theorem exists_isConnecting_of_quasiIso
    (hf : DGModule.quasiIsomorphisms Y.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)))
    (hX : ∀ e < 0, X.alg.1.obj.deg e = ⊥) (hY : ∀ e < 0, Y.alg.1.obj.deg e = ⊥)
    (hY₁ : ∀ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = 0 →
      ∃ c ∈ Y.alg.1.obj.deg 2, Y.alg.1.obj.d c = b)
    (hsurj : ∀ r ∈ CommDGAlgCat.zeroCycles Y.alg.1, ∃ c ∈ CommDGAlgCat.zeroCycles X.alg.1,
      ∃ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = (algMap f).hom.toAlgHom c - r)
    (hM : ∀ e < 0, X.module.toDGModule.HomologyVanishes e)
    (hm : m ∈ X.module.toDGModule.cycles 0)
    (hgen : ∀ x ∈ X.module.toDGModule.cycles 0, ∃ l ∈ CommDGAlgCat.zeroCycles X.alg.1,
      x - l • m ∈ X.module.toDGModule.boundaries 0)
    (hann : ∀ g ∈ CommDGAlgCat.zeroCycles X.alg.1, g • m ∈ X.module.toDGModule.boundaries 0 →
      ∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f).hom.toAlgHom g)
    {z : Y.module.toDGModule.carrier} (hz : z ∈ Y.module.toDGModule.cycles 1) :
    ∃ g ∈ CommDGAlgCat.zeroCycles X.alg.1, IsConnecting f m g z := by
  let q := DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)
  have hq : ∀ x, DGModuleOver.Hom.apply f x =
      q.toLinearMap (X.module.toBaseChange (algMap f).hom x) := fun x =>
    (congrArg (fun e => e.toLinearMap x) (DGModule.toBaseChangeHom_baseChangeLift
      (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))).symm
  obtain ⟨x, hx, hxz⟩ := (hf 1).1 z hz
  obtain ⟨g, hg, w, hw, hdw, a, ha, hda, v, hv, hdv⟩ :=
    SemifreeModule.exists_connecting_of_cycle (algMap f) hX hY hY₁ hsurj hM hm hgen hann hx
  refine ⟨g, hg, w, hw, hdw, a, ha, hda, ?_⟩
  have e : q.toLinearMap x - (DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m) ∈
      Y.module.toDGModule.boundaries 1 := by
    refine ⟨q.toLinearMap v, q.map_mem hv, ?_⟩
    refine (q.map_d v).symm.trans ((congrArg q.toLinearMap hdv).trans ?_)
    refine (map_sub q.toLinearMap _ _).trans (congrArg₂ (· - ·) rfl ?_)
    refine (map_sub q.toLinearMap _ _).trans (congrArg₂ (· - ·) (hq w).symm ?_)
    exact (q.toLinearMap.map_smul a _).trans (congrArg (a • ·) (hq m).symm)
  exact sub_sub_sub_cancel_left _ z (q.toLinearMap x) ▸
    (show (q.toLinearMap x - (DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m)) -
      (q.toLinearMap x - z) ∈ Y.module.toDGModule.boundaries 1 from sub_mem e hxz)

/-- **Along a base change only the square of the kernel has null connecting classes.** -/
theorem IsConnecting.mem_sq_of_mem_boundaries {z : Y.module.toDGModule.carrier}
    {g : CommDGAlgCat.zeroCycles X.alg.1} (h : IsConnecting f m g.1 z)
    (hz : z ∈ Y.module.toDGModule.boundaries 1)
    (hf : DGModule.quasiIsomorphisms Y.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)))
    (hX : ∀ e < 0, X.alg.1.obj.deg e = ⊥) (hY : ∀ e < 0, Y.alg.1.obj.deg e = ⊥)
    (hsurj : ∀ r ∈ CommDGAlgCat.zeroCycles Y.alg.1, ∃ c ∈ CommDGAlgCat.zeroCycles X.alg.1,
      ∃ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = (algMap f).hom.toAlgHom c - r)
    (hM : ∀ e < 0, X.module.toDGModule.HomologyVanishes e)
    (hm : m ∈ X.module.toDGModule.cycles 0)
    (hgen : ∀ x ∈ X.module.toDGModule.cycles 0, ∃ l ∈ CommDGAlgCat.zeroCycles X.alg.1,
      x - l • m ∈ X.module.toDGModule.boundaries 0)
    (hann : ∀ g ∈ CommDGAlgCat.zeroCycles X.alg.1, g • m ∈ X.module.toDGModule.boundaries 0 →
      ∃ a ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d a = (algMap f).hom.toAlgHom g) :
    CommDGAlgCat.toZeroHomology X.alg.1 g ∈
      RingHom.ker (CommDGAlgCat.zeroHomologyMap (algMap f)).toRingHom ^ 2 := by
  obtain ⟨w, hw, hdw, a, ha, hda, hzc⟩ := h
  let q := DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)
  let μ := (algMap f).hom
  let N := (X.module.baseChange μ).toDGModule
  let τ : X.module.toDGModule.carrier →+ N.carrier := X.module.toBaseChange μ
  have hq : ∀ x, DGModuleOver.Hom.apply f x = q.toLinearMap (τ x) := fun x =>
    (congrArg (fun e => e.toLinearMap x) (DGModule.toBaseChangeHom_baseChangeLift
      (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))).symm
  have h1 : τ w - a • τ m ∈ N.deg 1 := sub_mem (X.module.toBaseChange_mem μ hw)
    ((add_zero (1 : ℤ)) ▸ N.smul_mem ha (X.module.toBaseChange_mem μ hm.1 : τ m ∈ N.deg 0))
  refine SemifreeModule.mem_sq_of_connecting_boundary (algMap f) hX hY hsurj hM hm hgen hann hw hdw
    (a := a) ((hf 1).2 (τ w - a • τ m) ⟨h1, ?_⟩ ?_)
  · show N.d (τ w - a • τ m) = 0
    rw [map_sub, N.d_smul _ ha, show N.d (τ w) = τ (X.module.toDGModule.d w) from
      (X.module.toBaseChange_d μ w).symm, show N.d (τ m) = τ (X.module.toDGModule.d m) from
      (X.module.toBaseChange_d μ m).symm, hm.2, map_zero, smul_zero, smul_zero, add_zero, hdw, hda]
    exact sub_eq_zero.2 (X.module.toBaseChange_smul μ g.1 m)
  · have h := sub_mem hz hzc
    rw [sub_sub_cancel, hq, hq] at h
    exact (map_sub q.toLinearMap _ _).trans
      (congrArg (fun v => q.toLinearMap (τ w) - v) (q.toLinearMap.map_smul a _)) ▸ h

end DerivedGeometry.SemifreePair

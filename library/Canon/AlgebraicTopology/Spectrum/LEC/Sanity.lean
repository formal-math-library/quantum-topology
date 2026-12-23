import Canon.AlgebraicTopology.Spectrum.LEC
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Convex.Contractible
import Canon.Models.RealLineDiagonalHEP

universe u v

open CategoryTheory OnePoint unitInterval WithLp Topology CoordinateFree

/-- Every discrete space is LEC: its diagonal is clopen in `X × X`. -/
theorem locallyEquiconnectedSpace_of_discrete (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : LocallyEquiconnectedSpace X where
  homotopyExtension_diagonal W _ f H hH := by
    classical
    refine ⟨⟨fun q => if h : q.1.1 = q.1.2 then H (⟨q.1, h⟩, q.2) else f q.1, ?_⟩, ?_, ?_⟩
    · refine continuous_prod_of_discrete_left.2 fun p => ?_
      by_cases h : p.1 = p.2
      · refine (H.continuous.comp (continuous_const.prodMk continuous_id :
          Continuous fun t : I => ((⟨p, h⟩ : Set.diagonal X), t))).congr fun t => ?_
        rw [dif_pos (show (p, t).1.1 = (p, t).1.2 from h)]
        rfl
      · refine (continuous_const : Continuous fun _ : I => f p).congr fun t => ?_
        rw [dif_neg (show ¬(p, t).1.1 = (p, t).1.2 from h)]
    · intro p
      by_cases h : p.1 = p.2
      · simp only [ContinuousMap.coe_mk, dif_pos h]
        exact hH _
      · simp only [ContinuousMap.coe_mk, dif_neg h]
    · rintro ⟨a, ha⟩ t
      simp only [ContinuousMap.coe_mk, dif_pos (show a.1 = a.2 from ha)]

/-- A retract of an LEC space is LEC. -/
theorem locallyEquiconnectedSpace_of_retract {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [hY : LocallyEquiconnectedSpace Y] (s : C(X, Y)) (r : C(Y, X))
    (hrs : ∀ x, r (s x) = x) : LocallyEquiconnectedSpace X where
  homotopyExtension_diagonal W _ f H hH := by
    let ρ : C(Set.diagonal Y × I, Set.diagonal X × I) :=
      ⟨fun q => (⟨(r q.1.1.1, r q.1.1.2), congrArg r q.1.2⟩, q.2),
        ((((r.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (r.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk
            fun q : Set.diagonal Y => congrArg r q.2).comp continuous_fst).prodMk continuous_snd⟩
    obtain ⟨H'', h0, hd⟩ := hY.homotopyExtension_diagonal W (f.comp (r.prodMap r)) (H.comp ρ)
      fun a => hH _
    refine ⟨H''.comp ((s.prodMap s).prodMap (ContinuousMap.id I)), fun p => ?_, fun a t => ?_⟩
    · change H'' ((s p.1, s p.2), 0) = f p
      rw [h0]
      change f (r (s p.1), r (s p.2)) = f p
      rw [hrs, hrs]
    · change H'' ((s a.1.1, s a.1.2), t) = H (a, t)
      refine (hd ⟨(s a.1.1, s a.1.2), congrArg s a.2⟩ t).trans ?_
      change H (⟨(r (s a.1.1), r (s a.1.2)), _⟩, t) = H (a, t)
      congr 2
      exact Subtype.ext (Prod.ext (hrs _) (hrs _))

/-- The subspace `(ℚ × ℚ) × 0 ∪ Δℚ × I` of `(ℚ × ℚ) × I`. -/
abbrev ratDiagonalCylinder : Type := {p : (ℚ × ℚ) × I // p.1.1 = p.1.2 ∨ p.2 = 0}

/-- `ℚ` is not LEC: a deformation of `ℚ × ℚ` fixing the diagonal would have to move points off
the diagonal, and `ℚ` has no nonconstant paths. -/
theorem not_locallyEquiconnectedSpace_rat : ¬LocallyEquiconnectedSpace ℚ := by
  intro hQ
  let f : C(ℚ × ℚ, ratDiagonalCylinder) := ⟨fun p => ⟨(p, 0), Or.inr rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let H : C(Set.diagonal ℚ × I, ratDiagonalCylinder) := ⟨fun q => ⟨(q.1.1, q.2), Or.inl q.1.2⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
  obtain ⟨H', h0, hd⟩ := hQ.homotopyExtension_diagonal ratDiagonalCylinder f H fun _ => rfl
  have hpath : ∀ q : ℚ, Continuous fun t : I => (H' ((0, q), t)).1 :=
    fun q => continuous_subtype_val.comp
      (H'.continuous.comp (continuous_const.prodMk continuous_id))
  have hconst : ∀ q : ℚ, (H' ((0, q), 1)).1.1 = (0, q) := by
    intro q
    have e1 := (isPreconnected_univ.image _ ((continuous_fst.comp
      (continuous_fst.comp (hpath q))).continuousOn)).subsingleton
      ⟨1, trivial, rfl⟩ ⟨0, trivial, rfl⟩
    have e2 := (isPreconnected_univ.image _ ((continuous_snd.comp
      (continuous_fst.comp (hpath q))).continuousOn)).subsingleton
      ⟨1, trivial, rfl⟩ ⟨0, trivial, rfl⟩
    simp only [Function.comp_apply, h0] at e1 e2
    exact Prod.ext e1 e2
  have hoff : ∀ q : ℚ, q ≠ 0 → (H' ((0, q), 1)).1.2 = 0 := fun q hq =>
    ((H' ((0, q), 1)).2.resolve_left (by rw [hconst q]; exact fun h => hq h.symm))
  have hon : (H' ((0, 0), 1)).1.2 = 1 :=
    congrArg (fun w : ratDiagonalCylinder => w.1.2) (hd ⟨(0, 0), rfl⟩ 1)
  have hg : Continuous fun q : ℚ => (H' ((0, q), 1)).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp
      (H'.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
  have hopen : IsOpen ((fun q : ℚ => (H' ((0, q), 1)).1.2) ⁻¹' {0}ᶜ) :=
    isOpen_compl_singleton.preimage hg
  have heq : (fun q : ℚ => (H' ((0, q), 1)).1.2) ⁻¹' {0}ᶜ = {0} := by
    ext q
    by_cases hq : q = 0
    · subst hq
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hon, iff_true]
      exact fun h => by simpa using congrArg Subtype.val h
    · simp [hoff q hq, hq]
  exact not_isOpen_singleton (0 : ℚ) (heq ▸ hopen)

namespace CoordinateFree

noncomputable section

/-- The zero inner-product space. -/
abbrev zeroUniverse : Type := ↥(⊥ : Submodule ℝ ℝ)

/-- The only indexing set of the zero universe. -/
abbrev zeroIndexing : IndexingSet zeroUniverse := IndexingSet.univ

/-- Its only member `V = 0`. -/
def v₀ : zeroIndexing :=
  ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ zeroUniverse) from inferInstance⟩

/-- On the zero universe `i_{V,V}(x, a) = x` for every finite `a`. -/
theorem structureMap_zero (X : Prespectrum.{0, v} zeroIndexing) (V : zeroIndexing)
    (h : V.1 ≤ V.1) (x : X.space V) (c : ↥(V.1 ⊓ V.1ᗮ)) :
    X.structureMap V V h (x, OnePoint.some c) = x := by
  obtain rfl : c = 0 := Subsingleton.elim _ _
  exact X.structureMap_self V x

/-- Every prespectrum on the zero universe is a spectrum. -/
theorem isSpectrum_zero (X : Prespectrum.{0, v} zeroIndexing) : Prespectrum.IsSpectrum X := by
  intro V W h
  cases (Subsingleton.elim V W : V = W)
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 (OnePoint.some 0)
      left_inv := fun x => structureMap_zero X V h x 0
      right_inv := fun φ => by
        refine Subtype.ext (ContinuousMap.ext fun a => ?_)
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe c =>
          exact (structureMap_zero X V h _ c).trans
            (congrArg φ.1 (congrArg OnePoint.some (Subsingleton.elim 0 c)))
      continuous_toFun :=
        (X.structureMap V V h).curry.continuous.subtype_mk (X.structureMap_infty V V h)
      continuous_invFun := (continuous_eval_const (OnePoint.some 0)).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- On the zero universe every structure map is Σ-cofibrant (`X ∧ S⁰ ≅ X`). -/
theorem sigmaCofibrant_zero (X : Prespectrum.{0, v} zeroIndexing) (V W : zeroIndexing)
    (h : V.1 ≤ W.1) (T : Type v) [TopologicalSpace T] (t₀ : T) (f : C(X.space W, T))
    (H : C((X.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) × I, T))
    (hw : ∀ p t, (p.1 = X.base V ∨ p.2 = ∞) → H (p, t) = t₀)
    (h0 : ∀ p, H (p, 0) = f (X.structureMap V W h p)) :
    ∃ H' : C(X.space W × I, T), (∀ y, H' (y, 0) = f y) ∧ (∀ t, H' (X.base W, t) = t₀) ∧
      ∀ p t, H' (X.structureMap V W h p, t) = H (p, t) := by
  cases (Subsingleton.elim V W : V = W)
  refine ⟨H.comp ⟨fun q => ((q.1, OnePoint.some 0), q.2), by fun_prop⟩, fun y => ?_,
    fun t => hw _ t (Or.inl rfl), fun p t => ?_⟩
  · exact (h0 _).trans (congrArg f (structureMap_zero X V h y 0))
  · obtain ⟨x, a⟩ := p
    induction a using OnePoint.rec with
    | infty =>
      change H ((X.structureMap V V h (x, ∞), OnePoint.some 0), t) = H ((x, ∞), t)
      rw [X.structureMap_infty, hw (X.base V, OnePoint.some 0) t (Or.inl rfl),
        hw (x, ∞) t (Or.inr rfl)]
    | coe c =>
      change H ((X.structureMap V V h (x, OnePoint.some c), OnePoint.some 0), t) =
        H ((x, OnePoint.some c), t)
      rw [structureMap_zero, Subsingleton.elim c 0]

/-- The prespectrum on the zero universe with the single space `(Y, y₀)`. -/
def levelPrespectrum (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Prespectrum.{0, 0} zeroIndexing where
  space _ := Y
  base _ := y₀
  structureMap V W _ := ⟨fun p => p.2.elim y₀ fun _ => p.1, by
    have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
    refine continuous_prod_of_discrete_right.2 fun b => ?_
    induction b using OnePoint.rec with
    | infty => exact continuous_const
    | coe c => exact continuous_id⟩
  structureMap_base V W h a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The spectrum `levelPrespectrum Y y₀`. -/
def levelSpectrum (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Spectrum.{0, 0} zeroIndexing :=
  ⟨levelPrespectrum Y y₀, isSpectrum_zero _⟩

/-- A prespectrum on the zero universe whose space is LEC is an LEC prespectrum. -/
theorem levelPrespectrum_isLEC (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (hY : LocallyEquiconnectedSpace Y) : (levelPrespectrum Y y₀).IsLEC :=
  ⟨fun V W h T _ t₀ f H _ hw h0 => sigmaCofibrant_zero _ V W h T t₀ f H hw h0, fun _ => hY⟩

/-- The prespectrum with space `Bool` (structure map `Bool ∧ S⁰ ≅ Bool`) is LEC. -/
theorem levelPrespectrum_bool_isLEC : (levelPrespectrum Bool true).IsLEC :=
  levelPrespectrum_isLEC Bool true (locallyEquiconnectedSpace_of_discrete Bool)

/-- The prespectrum with space `ℚ` is not LEC. -/
theorem not_isLEC_levelPrespectrum_rat : ¬(levelPrespectrum ℚ 0).IsLEC :=
  fun h => not_locallyEquiconnectedSpace_rat (h.locallyEquiconnected v₀)

/-- The prespectrum with space `Bool` is CW (`Bool` is a Hausdorff CW complex, not contractible). -/
theorem levelPrespectrum_bool_isCW : (levelPrespectrum Bool true).IsCW :=
  ⟨levelPrespectrum_bool_isLEC, fun _ => ⟨Bool, inferInstance, inferInstance,
    ⟨Topology.CWComplex.OfDiscreteClosed ⟨inferInstance⟩ isClosed_univ⟩,
    ⟨ContinuousMap.HomotopyEquiv.refl Bool⟩⟩⟩

/-- The prespectrum with space `ℚ` is not CW. -/
theorem not_isCW_levelPrespectrum_rat : ¬(levelPrespectrum ℚ 0).IsCW :=
  fun h => not_isLEC_levelPrespectrum_rat h.isLEC

/-- The indexing set of all (finite-dimensional) subspaces of `ℝ`: `0` and `ℝ`. -/
abbrev realIndexing : IndexingSet ℝ := IndexingSet.univ

open scoped Classical in
/-- The prespectrum on the universe `ℝ` with `X_0 = Bool` (base `true`) and `X_ℝ = {true}` a
point: `X_V = {b : Bool // V = ℝ → b = true}`, `i_{0,ℝ}` collapsing `Bool ∧ S^ℝ` to the point. -/
def boolPointPrespectrum : Prespectrum.{0, 0} realIndexing where
  space V := {b : Bool // V.1 = ⊤ → b = true}
  base _ := ⟨true, fun _ => rfl⟩
  structureMap V W _ :=
    ⟨fun p => ⟨if W.1 = ⊤ then true else p.2.elim true fun _ => p.1.1, fun hW => if_pos hW⟩, by
      refine Continuous.subtype_mk ?_ _
      by_cases hW : W.1 = ⊤
      · simp only [hW, if_true]
        exact continuous_const
      · have : Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
          rw [(Ideal.eq_bot_or_top W.1).resolve_right hW, bot_inf_eq]
          infer_instance
        have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
        exact continuous_of_discreteTopology⟩
  structureMap_base V W h a := by
    refine Subtype.ext ?_
    induction a using OnePoint.rec <;> split_ifs <;> rfl
  structureMap_infty V W h x := Subtype.ext (by split_ifs <;> rfl)
  structureMap_self V x := by
    refine Subtype.ext ?_
    change (if V.1 = ⊤ then true else x.1) = x.1
    split_ifs with hV
    · exact (x.2 hV).symm
    · rfl
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    refine Subtype.ext ?_
    change (if V₃.1 = ⊤ then true else (if V₂.1 = ⊤ then true else x.1)) =
      (if V₃.1 = ⊤ then true else x.1)
    split_ifs with h₃ h₂ <;> first | rfl | exact absurd (top_le_iff.1 (h₂ ▸ h₂₃)) h₃

/-- The levels of `boolPointPrespectrum` are LEC (discrete). -/
theorem locallyEquiconnectedSpace_boolPointPrespectrum (V : realIndexing) :
    LocallyEquiconnectedSpace (boolPointPrespectrum.space V) :=
  have : DiscreteTopology (boolPointPrespectrum.space V) :=
    inferInstanceAs (DiscreteTopology {b : Bool // V.1 = ⊤ → b = true})
  locallyEquiconnectedSpace_of_discrete _

/-- `boolPointPrespectrum` is not LEC although its levels are: `i_{0,ℝ}` is not injective, and
`H((false, a), t) = (a ≠ ∞ ∧ t > 1/2)` (into Sierpiński space, based at `False`) is a based
homotopy of `X_0 ∧ S^ℝ` from `f ∘ i_{0,ℝ}` (`f` constant) that does not factor through `X_ℝ`. -/
theorem not_isLEC_boolPointPrespectrum : ¬boolPointPrespectrum.IsLEC := by
  intro hX
  let V : realIndexing := ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ ℝ) from inferInstance⟩
  let W : realIndexing := ⟨⊤, show FiniteDimensional ℝ (⊤ : Submodule ℝ ℝ) from inferInstance⟩
  have hVW : V.1 ≤ W.1 := le_top
  let H : C((boolPointPrespectrum.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) × I, Prop) :=
    ⟨fun q => q.1.1.1 = false ∧ q.1.2 ≠ ∞ ∧ (1 / 2 : ℝ) < q.2, continuous_Prop.2 <|
      ((isOpen_discrete {b : Bool | b = false}).preimage (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))).inter
      ((isClosed_infty.isOpen_compl.preimage (continuous_snd.comp continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)))⟩
  obtain ⟨H', -, hbase, hext⟩ := hX.sigmaCofibrant V W hVW Prop False (.const _ False) H rfl
    (fun p t hp => eq_false fun hH => by
      rcases hp with hp | hp
      · exact Bool.noConfusion (hH.1.symm.trans (congrArg Subtype.val hp))
      · exact hH.2.1 hp)
    (fun p => eq_false fun hH => by
      have := hH.2.2
      norm_num at this)
  let p : boolPointPrespectrum.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ) :=
    (⟨false, fun h => absurd h bot_ne_top⟩, OnePoint.some 0)
  have hp : boolPointPrespectrum.structureMap V W hVW p = boolPointPrespectrum.base W :=
    Subtype.ext (((boolPointPrespectrum.structureMap V W hVW p).2 rfl).trans rfl)
  have hH : H (p, 1) := ⟨rfl, OnePoint.coe_ne_infty _, by norm_num⟩
  rw [← hext p 1, hp, hbase 1] at hH
  exact hH

/-- A spectrum whose underlying prespectrum is LEC is an LEC spectrum (`D = E`, `η = 1`). -/
theorem Spectrum.isLEC_of_isLEC_obj {U : Type u} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {A : IndexingSet U} (E : Spectrum.{u, v} A) (h : E.obj.IsLEC) :
    E.IsLEC :=
  ⟨E.obj, 𝟙 _, h, fun _ => ⟨fun g₁ g₂ hg => ObjectProperty.hom_ext _ (by simpa using hg),
    fun φ => ⟨ObjectProperty.homMk φ, by simp⟩⟩⟩

/-- The spectrum with space `Bool` is LEC. -/
theorem levelSpectrum_bool_isLEC : (levelSpectrum Bool true).IsLEC :=
  Spectrum.isLEC_of_isLEC_obj _ levelPrespectrum_bool_isLEC

/-- The spectrum with space `ℚ` is not LEC: from `η : D → E` universal, `E_0 = ℚ` is a retract of
the LEC space `D_0`. -/
theorem not_isLEC_levelSpectrum_rat : ¬(levelSpectrum ℚ 0).IsLEC := by
  rintro ⟨D, η, hD, hu⟩
  obtain ⟨g, hg⟩ := (hu ⟨D, isSpectrum_zero D⟩).2 (𝟙 D)
  replace hg : η ≫ g.hom = 𝟙 D := hg
  have key : g.hom ≫ η = 𝟙 _ := by
    have hE : η ≫ (ObjectProperty.homMk (g.hom ≫ η) : levelSpectrum ℚ 0 ⟶ _).hom =
        η ≫ (ObjectProperty.homMk (𝟙 _) : levelSpectrum ℚ 0 ⟶ levelSpectrum ℚ 0).hom := by
      simp only [ObjectProperty.homMk_hom]
      rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]
    simpa using congrArg (fun k => k.hom) ((hu (levelSpectrum ℚ 0)).1 hE)
  have hx : ∀ x, η.map v₀ (g.hom.map v₀ x) = x := fun x =>
    congrArg (fun k : (levelSpectrum ℚ 0).obj ⟶ (levelSpectrum ℚ 0).obj => k.map v₀ x) key
  have := hD.locallyEquiconnected v₀
  exact not_locallyEquiconnectedSpace_rat
    (locallyEquiconnectedSpace_of_retract (g.hom.map v₀) (η.map v₀) hx)

section LinearIsometry

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type v} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- The colimit topology is finer than the norm topology. -/
theorem colimitTopology_le : colimitTopology U ≤ (inferInstance : TopologicalSpace U) :=
  iSup_le fun _ => continuous_iff_coinduced_le.1 continuous_subtype_val

/-- On a finite-dimensional space the colimit topology is the norm topology. -/
theorem colimitTopology_eq_of_finiteDimensional [FiniteDimensional ℝ U] :
    colimitTopology U = (inferInstance : TopologicalSpace U) := by
  refine le_antisymm colimitTopology_le (le_iSup_of_le ⟨⊤, inferInstance⟩ fun s hs => ?_)
  rw [isOpen_coinduced, isOpen_induced_iff] at hs
  obtain ⟨o, ho, hos⟩ := hs
  have hsurj : Function.Surjective ((↑) : (⊤ : Submodule ℝ U) → U) :=
    fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  rwa [← hsurj.preimage_injective hos]

/-- Evaluation `J(U, U') → U'`, `f ↦ f u`, is continuous (`U'` with its norm topology). -/
theorem LinearIsometrySpace.continuous_apply (u : U) :
    Continuous fun f : LinearIsometrySpace U U' => f u := by
  have key : Continuous[inferInstance, colimitTopology U']
      (fun f : LinearIsometrySpace U U' => f u) := by
    let _ := colimitTopology U
    let _ := colimitTopology U'
    exact (continuous_eval_const (F := C(U, U')) u).comp
      (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap))
  exact continuous_le_rng (colimitTopology_le (U := U')) key

/-- There is no linear isometry `ℝ² → ℝ`: `J(ℝ², ℝ)` is empty. -/
theorem LinearIsometrySpace.isEmpty_euclideanSpace_two :
    IsEmpty (LinearIsometrySpace (EuclideanSpace ℝ (Fin 2)) ℝ) :=
  ⟨fun f => by
    have := LinearMap.finrank_le_finrank_of_injective
      (f := f.toLinearIsometry.toLinearMap) f.toLinearIsometry.injective
    simp at this⟩

set_option hygiene false in
/-- `ℒ(j) = J(U^j, U)`. -/
local notation "ℒ(" j ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin j => U) U

/-- For finite-dimensional `U` no isometry `U^j → U` has infinite-codimensional image. -/
theorem LinearIsometrySpace.infiniteCodim_eq_empty [FiniteDimensional ℝ U] (j : ℕ) :
    LinearIsometrySpace.infiniteCodim U j = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hf => hf inferInstance

/-- For infinite-dimensional `U` the unique point of `ℒ(0)` lies in `ℒ⁰(0)`. -/
theorem LinearIsometrySpace.mem_infiniteCodim_zero (hU : ¬FiniteDimensional ℝ U) (f : ℒ(0)) :
    f ∈ LinearIsometrySpace.infiniteCodim U 0 := by
  have hr : LinearMap.range f.toLinearIsometry.toLinearMap = ⊥ := by
    rw [LinearMap.range_eq_bot]
    ext x
    have : x = 0 := PiLp.ext fun i => i.elim0
    simp [this]
  show ¬_
  intro h
  rw [hr, Submodule.bot_orthogonal_eq_top] at h
  exact hU (Module.Finite.equiv Submodule.topEquiv)

/-- The operad composite `(g, a, b) ↦ g ∘ (a ⊕ b)` descends to `ℒ̂(j)`. -/
theorem LinearIsometrySpace.exists_lift_composite (j : ℕ) :
    ∃ Φ : LinearIsometrySpace.balancedProduct U j → (PiLp 2 fun _ : Fin j => U) → U,
      ∀ (g : ℒ(2)) (a : ℒ(0)) (b : ℒ(j)) x,
        Φ (Quot.mk _ (g, a, b)) x = g (toLp 2 ![a 0, b x]) := by
  refine ⟨Quot.lift (fun p x => p.1 (toLp 2 ![p.2.1 0, p.2.2 x])) ?_, fun _ _ _ _ => rfl⟩
  rintro ⟨g, a, b⟩ ⟨g', a', b'⟩ ⟨h₁, h₂, hg, ha, hb⟩
  funext x
  simp only at hg ha hb ⊢
  rw [hg, ha, hb]
  simp

/-- For `U = ℝ`, `ℒ(2) = J(ℝ², ℝ)` is empty, hence so is `ℒ̂(j)`. -/
theorem LinearIsometrySpace.isEmpty_balancedProduct_real (j : ℕ) :
    IsEmpty (LinearIsometrySpace.balancedProduct ℝ j) :=
  ⟨fun q => Quot.inductionOn q fun p => isEmpty_euclideanSpace_two.false p.1⟩

end LinearIsometry

end

end CoordinateFree

noncomputable section

namespace CoordinateFree.LECPrep

open CoordinateFree unitInterval OnePoint

/-- `S^{V-V} = S⁰`: `V ⊓ Vᗮ = 0`. -/
theorem eq_zero_of_mem_inf_orthogonal {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (V : Submodule ℝ U) (c : ↥(V ⊓ Vᗮ)) : c = 0 :=
  Subtype.ext ((Submodule.mem_bot ℝ).1 ((Submodule.inf_orthogonal_eq_bot V).le c.2))

/-- On any prespectrum `i_{V,V}(x, a) = x`: `S^{V-V} = S⁰`, as `V ⊓ Vᗮ = 0`. -/
theorem structureMap_self_some {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {A : IndexingSet U} (X : Prespectrum A) (V : A) (h : V.1 ≤ V.1) (x : X.space V)
    (c : ↥(V.1 ⊓ V.1ᗮ)) : X.structureMap V V h (x, OnePoint.some c) = x := by
  obtain rfl : c = 0 := eq_zero_of_mem_inf_orthogonal V.1 c
  exact X.structureMap_self V x

/-- Every `i_{V,V}` is Σ-cofibrant (it is the identification `X_V ∧ S⁰ ≅ X_V`). -/
theorem sigmaCofibrant_self {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {A : IndexingSet U} (X : Prespectrum.{_, 0} A) (V : A) (h : V.1 ≤ V.1) (T : Type)
    [TopologicalSpace T] (t₀ : T) (f : C(X.space V, T))
    (H : C((X.space V × OnePoint ↥(V.1 ⊓ V.1ᗮ)) × I, T))
    (hw : ∀ p t, (p.1 = X.base V ∨ p.2 = ∞) → H (p, t) = t₀)
    (h0 : ∀ p, H (p, 0) = f (X.structureMap V V h p)) :
    ∃ H' : C(X.space V × I, T), (∀ y, H' (y, 0) = f y) ∧ (∀ t, H' (X.base V, t) = t₀) ∧
      ∀ p t, H' (X.structureMap V V h p, t) = H (p, t) := by
  refine ⟨H.comp ⟨fun q => ((q.1, OnePoint.some 0), q.2), by fun_prop⟩, fun y => ?_,
    fun t => hw _ t (Or.inl rfl), fun p t => ?_⟩
  · exact (h0 _).trans (congrArg f (structureMap_self_some X V h y 0))
  · obtain ⟨x, a⟩ := p
    induction a using OnePoint.rec with
    | infty =>
      change H ((X.structureMap V V h (x, ∞), OnePoint.some 0), t) = H ((x, ∞), t)
      rw [X.structureMap_infty, hw (X.base V, OnePoint.some 0) t (Or.inl rfl),
        hw (x, ∞) t (Or.inr rfl)]
    | coe c =>
      change H ((X.structureMap V V h (x, OnePoint.some c), OnePoint.some 0), t) =
        H ((x, OnePoint.some c), t)
      rw [structureMap_self_some, eq_zero_of_mem_inf_orthogonal V.1 c]

/-- The shift desuspension `F_ℝ S⁰` on the universe `ℝ` (indexing set of all its subspaces):
`X_V = {b : Bool // V = 0 → b = true}`, i.e. `X_0 = *` and `X_ℝ = S⁰ = Bool` (base `true`);
`i_{ℝ,ℝ}` is `S⁰ ∧ S⁰ ≅ S⁰` and `i_{0,ℝ}`, `i_{0,0}` are the maps out of the point. -/
def shiftDesuspension : Prespectrum.{0, 0} realIndexing where
  space V := {b : Bool // V.1 = ⊥ → b = true}
  base _ := ⟨true, fun _ => rfl⟩
  structureMap V W h :=
    ⟨fun p => ⟨p.2.elim true fun _ => p.1.1, fun hW => by
      obtain ⟨x, a⟩ := p
      induction a using OnePoint.rec with
      | infty => rfl
      | coe c => exact x.2 (le_bot_iff.1 (hW ▸ h))⟩, by
      by_cases hV : V.1 = ⊥
      · refine (continuous_const (y := (⟨true, fun _ => rfl⟩ :
          {b : Bool // W.1 = ⊥ → b = true}))).congr fun p => Subtype.ext ?_
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty => exact (rfl : true = true)
        | coe c => exact (x.2 hV).symm
      · have hV' : V.1 = ⊤ := (Ideal.eq_bot_or_top V.1).resolve_left hV
        have : Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
          rw [hV', Submodule.top_orthogonal_eq_bot, inf_bot_eq]
          infer_instance
        have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
        exact continuous_of_discreteTopology⟩
  structureMap_base V W h a := by
    refine Subtype.ext ?_
    induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The levels of `F_ℝ S⁰` are discrete. -/
instance discreteTopology_shiftDesuspension (V : realIndexing) :
    DiscreteTopology (shiftDesuspension.space V) :=
  inferInstanceAs (DiscreteTopology {b : Bool // V.1 = ⊥ → b = true})

/-- The shift desuspension `F_ℝ S⁰` is an LEC prespectrum: `i_{0,ℝ}` is the inclusion of the
basepoint of `S⁰` (a based cofibration), `i_{V,V}` is `X_V ∧ S⁰ ≅ X_V`, and the levels are
discrete. Both levels are discrete, so `locallyEquiconnected` is the clopen-diagonal case split,
and on `X_0 × S^ℝ` the homotopy is forced constant at `t₀` (`X_0` is a point), so no homotopy is
extended; at `V = W` the map is the identification `X_V ∧ S⁰ ≅ X_V`.
This example is not taken from the source; compare Elmendorf–Kriz–Mandell–May, Ch. X,
Lemma 4.5 (a lemma on Σ-cofibrancy, not on LEC), p. 189, and its proof there.
Non-examples: `not_isLEC_boolPointPrespectrum`, `not_isLEC_levelPrespectrum_rat`.
Catalogue: ht-def-lec-prespectrum. -/
theorem shiftDesuspension_isLEC_prepWitness : shiftDesuspension.IsLEC where
  sigmaCofibrant V W h T _ t₀ f H hf hw h0 := by
    by_cases hV : V.1 = ⊥
    · have hpt : ∀ p, shiftDesuspension.structureMap V W h p = shiftDesuspension.base W := by
        rintro ⟨x, a⟩
        refine Subtype.ext ?_
        induction a using OnePoint.rec with
        | infty => rfl
        | coe c => exact x.2 hV
      refine ⟨f.comp ContinuousMap.fst, fun _ => rfl, fun _ => hf, fun p t => ?_⟩
      change f (shiftDesuspension.structureMap V W h p) = H (p, t)
      rw [hpt, hf]
      exact (hw p t (Or.inl (Subtype.ext (p.1.2 hV)))).symm
    · have hV' : V.1 = ⊤ := (Ideal.eq_bot_or_top V.1).resolve_left hV
      obtain rfl : V = W := Subtype.ext (le_antisymm h (hV' ▸ le_top))
      exact sigmaCofibrant_self _ V h T t₀ f H hw h0
  locallyEquiconnected _ := locallyEquiconnectedSpace_of_discrete _

/-- The shift desuspension `F_ℝ S⁰` is a CW prespectrum: LEC, and each level (`*`, `S⁰`) is
itself a discrete Hausdorff CW complex with 0-cells only, no cell attached, the homotopy
equivalence being the identity. This example is not taken from the source.
Catalogue: ht-def-cw-prespectrum. -/
theorem shiftDesuspension_isCW_prepWitness : shiftDesuspension.IsCW :=
  ⟨shiftDesuspension_isLEC_prepWitness, fun V => ⟨shiftDesuspension.space V, inferInstance,
    inferInstance, ⟨Topology.CWComplex.OfDiscreteClosed ⟨inferInstance⟩ isClosed_univ⟩,
    ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩⟩

/-- The unit frame `c ↦ c e₀` in `J(ℝ, ℓ²)`, `ℓ² = ℓ²(ℕ, ℝ)`: a unit vector (1-frame) of `ℓ²`.
`ℓ²` is not a universe in the source's sense (a Hilbert space: no expanding sequence of
finite-dimensional subspaces exhausts it); a 1-frame tests no orthogonality; the topology of `J`
is not touched. This example is not taken from the source; compare the discussion of Stiefel
manifolds in Elmendorf–Kriz–Mandell–May, Ch. XI §1, p. 198.
See also `linearIsometrySpace_real_lp_eval_one_bijective` and
`not_surjective_unitFrame_prepWitness`.
Catalogue: ht-con-space-of-linear-isometries. -/
def unitFrame_prepWitness : LinearIsometrySpace ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  ⟨{ toLinearMap := LinearMap.toSpanSingleton ℝ _ (lp.single 2 0 1)
     norm_map' := fun c => by
       simp [norm_smul, lp.norm_single (by norm_num : (0 : ENNReal) < 2)] }⟩

/-- Unfolding the definition, `unitFrame_prepWitness` sends `1` to
the basis vector `e₀`. -/
theorem unitFrame_prepWitness_one : unitFrame_prepWitness 1 = lp.single 2 0 1 := one_smul ℝ _

/-- The 1-frames of `ℓ²` are its unit vectors: `f ↦ f 1` is a bijection from `J(ℝ, ℓ²)` onto
the unit sphere of `ℓ²` (continuity is not in the statement). This is the shape at `q = 1`,
not the source's statement, since `ℓ²` is not a universe of the source; compare
Elmendorf–Kriz–Mandell–May, Ch. XI §1, p. 198. -/
theorem linearIsometrySpace_real_lp_eval_one_bijective :
    Function.Bijective fun f : LinearIsometrySpace ℝ (lp (fun _ : ℕ => ℝ) 2) =>
      (⟨f 1, mem_sphere_zero_iff_norm.2 ((f.toLinearIsometry.norm_map 1).trans norm_one)⟩ :
        Metric.sphere (0 : lp (fun _ : ℕ => ℝ) 2) 1) := by
  constructor
  · rintro ⟨f⟩ ⟨g⟩ hfg
    have h1 : f 1 = g 1 := congrArg Subtype.val hfg
    congr 1
    refine LinearIsometry.ext fun c => ?_
    rw [← mul_one c, ← smul_eq_mul, f.map_smul, g.map_smul, h1]
  · rintro ⟨v, hv⟩
    have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    let F : ℝ →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2 := ⟨LinearMap.toSpanSingleton ℝ _ v, fun c => by
      rw [LinearMap.toSpanSingleton_apply, norm_smul, hv', mul_one]⟩
    refine ⟨⟨F⟩, Subtype.ext ?_⟩
    exact one_smul ℝ v

/-- Separation of the model, true of every frame: `unitFrame_prepWitness` is not onto `ℓ²` (`e₁`
is not a multiple of `e₀`), whereas the identity of `J(ℝ, ℝ)` is onto
(`surjective_linearIsometrySpace_id_real`). -/
theorem not_surjective_unitFrame_prepWitness : ¬Function.Surjective unitFrame_prepWitness := by
  intro h
  obtain ⟨c, hc⟩ := h (lp.single 2 1 1)
  have h1 := congrArg (fun v : lp (fun _ : ℕ => ℝ) 2 => v 1) hc
  change (c • lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) 1 = _ at h1
  rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne 2 0 _ (by norm_num : (1 : ℕ) ≠ 0),
    lp.single_apply_self, smul_zero] at h1
  exact zero_ne_one h1

/-- The identity of `J(ℝ, ℝ)` is onto: the property that `not_surjective_unitFrame_prepWitness`
denies at the unit frame of `ℓ²` holds here. -/
theorem surjective_linearIsometrySpace_id_real :
    Function.Surjective (⟨LinearIsometry.id⟩ : LinearIsometrySpace ℝ ℝ) :=
  fun c => ⟨c, rfl⟩

/-- In an infinite-dimensional `U` the colimit topology of the finite-dimensional subspaces is
strictly finer than the norm topology: for `v_n` linearly independent, `x_n = v_n/((n+1)‖v_n‖)`
meets each finite-dimensional subspace in finitely many points, so `{x_n}` is colimit-closed, but
`x_n → 0 ∉ {x_n}` in norm. Catches a colimit taken over all subspaces (including `U` itself),
which is the norm topology.
Catalogue: ht-con-space-of-linear-isometries. -/
theorem colimitTopology_ne_of_not_finiteDimensional {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (hU : ¬FiniteDimensional ℝ U) :
    colimitTopology U ≠ (inferInstance : TopologicalSpace U) := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ U
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℝ U) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hU (Module.Finite.of_basis b)
  let e : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℝ U := Infinite.natEmbedding _
  let v : ℕ → U := fun n => b (e n)
  have hv : LinearIndependent ℝ v := b.linearIndependent.comp (⇑e) e.injective
  have hv0 : ∀ n, v n ≠ 0 := hv.ne_zero
  let c : ℕ → ℝ := fun n => (((n : ℝ) + 1) * ‖v n‖)⁻¹
  have hc : ∀ n, c n ≠ 0 := fun n =>
    inv_ne_zero (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 (hv0 n)))
  let x : ℕ → U := fun n => c n • v n
  have hx0 : ∀ n, x n ≠ 0 := fun n => smul_ne_zero (hc n) (hv0 n)
  have hnorm : ∀ n : ℕ, ‖x n‖ = 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : 0 < ‖v n‖ := norm_pos_iff.2 (hv0 n)
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [x, c, norm_smul, norm_inv, norm_mul, Real.norm_eq_abs, abs_of_pos h1,
      abs_of_pos h2]
    field_simp
  have hcl : IsClosed[colimitTopology U] (Set.range x) := by
    rw [colimitTopology, isClosed_iSup_iff]
    intro V
    rw [isClosed_coinduced]
    have := V.2
    have hfin : Finite {n // v n ∈ V.1} :=
      (LinearIndependent.of_comp V.1.subtype
        (hv.comp Subtype.val Subtype.val_injective) :
          LinearIndependent ℝ fun n : {n // v n ∈ V.1} => (⟨v n, n.2⟩ : V.1)).finite
    refine Set.Finite.isClosed ((Set.finite_range fun n : {n // v n ∈ V.1} =>
      (⟨x n, V.1.smul_mem _ n.2⟩ : V.1)).subset ?_)
    rintro ⟨y, hy⟩ ⟨n, rfl⟩
    exact ⟨⟨n, (Submodule.smul_mem_iff V.1 (hc n)).1 hy⟩, rfl⟩
  intro h
  rw [h] at hcl
  have ht : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hnorm] using tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := hcl.closure_subset
    (mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun n => ⟨n, rfl⟩))
  exact hx0 n hn

end CoordinateFree.LECPrep

end

namespace CoordinateFree.LECPrep

/-- The two-point discrete space `Bool` is LEC, its diagonal being clopen: the degenerate term,
where the homotopy extension is a case split and no homotopy is really extended.
Catalogue: ht-def-locally-equiconnected-space. -/
theorem locallyEquiconnectedSpace_bool : LocallyEquiconnectedSpace Bool :=
  locallyEquiconnectedSpace_of_discrete Bool

/-- The real line `ℝ` is an LEC space: the inclusion of its diagonal `Δℝ ⊆ ℝ × ℝ` has the
homotopy extension property. A homotopy `H` of the diagonal starting at `f|Δ` extends by
`((x, y), t) ↦ f(x, y - c)` for `t ≤ |y - x|`, `c` being `y - x` clamped to `[-t, t]` (the point
is pushed towards the diagonal at speed one), and by `((x, y), t) ↦ H((x, x), t - |y - x|)` for
`t ≥ |y - x|`. The real line is a CW complex (0-cells the integers, 1-cells the unit intervals);
this is not formalized here. It is convex, so all of `ℝ × ℝ` deforms onto the diagonal:
`locally` is not tested. Non-example: `not_locallyEquiconnectedSpace_rat`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467, §3, Application before Proposition 11, for the
definition of LEC spaces. The standard definition names the class of LEC spaces, not ℝ.
Catalogue: ht-def-locally-equiconnected-space. -/
theorem locallyEquiconnectedSpace_real : LocallyEquiconnectedSpace ℝ :=
  ⟨RealLineDiagonalHEP.hep_diagonal⟩

/-- A standard assertion about LEC spaces,
at the real line (the statement names only Mathlib's ℝ; the proof goes through the class field):
every point `x` is a nondegenerate basepoint, i.e. `{x} → ℝ` has the homotopy extension property.
It is derived from `locallyEquiconnectedSpace_real` by a device special to ℝ (subtraction), not by
the general argument, and it holds at discrete spaces too: extend the homotopy
`((a, a), t) ↦ h t` of the diagonal from `(a, b) ↦ f(x + a - b)` and restrict to the line
`ℝ × {x}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: Miller, Lectures on Algebraic Topology, Definition 44.2; Warner, Topics in Topology and
Homotopy Theory, arXiv:2007.02467, §3, after Proposition 12.
Catalogue: ht-def-locally-equiconnected-space. -/
theorem hep_point_real (x : ℝ) (W : Type) [TopologicalSpace W] (f : C(ℝ, W))
    (h : C(unitInterval, W)) (h0 : h 0 = f x) :
    ∃ H' : C(ℝ × unitInterval, W), (∀ y, H' (y, 0) = f y) ∧ ∀ t, H' (x, t) = h t := by
  obtain ⟨H, hH0, hHd⟩ := locallyEquiconnectedSpace_real.homotopyExtension_diagonal W
    (f.comp ⟨fun p : ℝ × ℝ => x + p.1 - p.2, by fun_prop⟩)
    (h.comp ⟨fun q : Set.diagonal ℝ × unitInterval => q.2, continuous_snd⟩)
    fun a => by
      change h 0 = f (x + a.1.1 - a.1.2)
      rw [show a.1.1 = a.1.2 from a.2, add_sub_cancel_right, h0]
  refine ⟨H.comp ⟨fun q : ℝ × unitInterval => ((q.1, x), q.2), by fun_prop⟩, fun y => ?_,
    fun t => ?_⟩
  · change H ((y, x), 0) = f y
    rw [hH0]
    change f (x + y - x) = f y
    rw [add_sub_cancel_left]
  · exact hHd ⟨(x, x), rfl⟩ t

/-- A fact of Mathlib's ℝ, naming nothing of the module; the separation clause of the
predicate is the non-example `not_locallyEquiconnectedSpace_rat`. The degenerate terms
`locallyEquiconnectedSpace_bool` and `locallyEquiconnectedSpace_of_discrete` cover only spaces
whose diagonal is open (discrete spaces, diagonal clopen, the extension a case split), while the
diagonal of the real line is not an open subset of the plane. The non-example is
`not_locallyEquiconnectedSpace_rat`: the diagonal of ℚ is not open either, and ℚ is not LEC.
Catalogue: ht-def-locally-equiconnected-space. -/
theorem not_isOpen_diagonal_real : ¬IsOpen (Set.diagonal ℝ) :=
  RealLineDiagonalHEP.not_isOpen_diagonal

end CoordinateFree.LECPrep

noncomputable section

namespace CoordinateFree.LECPrep

/-- The index `ℝ` of the universe `ℝ`. -/
abbrev realTop : realIndexing :=
  ⟨⊤, show FiniteDimensional ℝ (⊤ : Submodule ℝ ℝ) from inferInstance⟩

/-- The shift desuspension `F_ℝ Y` of a based space `(Y, y₀)` on the universe `ℝ` (indexing set
of all its subspaces): `X_V = {y : Y // V = 0 → y = y₀}`, i.e. `X_0 = *` and `X_ℝ = Y`;
`i_{0,W}` is the map out of the point (the inclusion of the basepoint) and `i_{ℝ,ℝ}` is the
identification `Y ∧ S⁰ ≅ Y`. -/
def shiftDesuspensionOf (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Prespectrum.{0, 0} realIndexing where
  space V := {y : Y // V.1 = ⊥ → y = y₀}
  base _ := ⟨y₀, fun _ => rfl⟩
  structureMap V W h :=
    ⟨fun p => ⟨p.2.elim y₀ fun _ => p.1.1, fun hW => by
      obtain ⟨x, a⟩ := p
      induction a using OnePoint.rec with
      | infty => rfl
      | coe c => exact x.2 (le_bot_iff.1 (hW ▸ h))⟩, by
      by_cases hV : V.1 = ⊥
      · refine (continuous_const (y := (⟨y₀, fun _ => rfl⟩ :
          {y : Y // W.1 = ⊥ → y = y₀}))).congr fun p => Subtype.ext ?_
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty => rfl
        | coe c => exact (x.2 hV).symm
      · have hV' : V.1 = ⊤ := (Ideal.eq_bot_or_top V.1).resolve_left hV
        have : Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
          rw [hV', Submodule.top_orthogonal_eq_bot, inf_bot_eq]
          infer_instance
        have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
        refine continuous_prod_of_discrete_right.2 fun b => ?_
        induction b using OnePoint.rec with
        | infty =>
          exact (continuous_const (X := {y : Y // V.1 = ⊥ → y = y₀}) (y := y₀)).subtype_mk _
        | coe c =>
          exact (continuous_subtype_val (p := fun y : Y => V.1 = ⊥ → y = y₀)).subtype_mk _⟩
  structureMap_base V W h a := by
    refine Subtype.ext ?_
    induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- A level `X_V` of `F_ℝ Y` with `V ≠ 0` is `Y` itself. -/
def shiftDesuspensionOf_homeomorph (Y : Type) [TopologicalSpace Y] (y₀ : Y) (V : realIndexing)
    (hV : V.1 ≠ ⊥) : (shiftDesuspensionOf Y y₀).space V ≃ₜ Y where
  toFun := Subtype.val
  invFun y := ⟨y, fun h => absurd h hV⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Identification: the level `X_ℝ` of `F_ℝ(ℝ, 0)` is the real line. -/
def shiftDesuspensionOf_real_top : (shiftDesuspensionOf ℝ 0).space realTop ≃ₜ ℝ :=
  shiftDesuspensionOf_homeomorph ℝ 0 realTop top_ne_bot

/-- `F_ℝ Y` is an LEC prespectrum when `Y` is LEC: each level is a retract of `Y` (the point
`X_0` by the constant map, `X_ℝ = Y` by the identity), `i_{0,W}` is the inclusion of the
basepoint, where a based homotopy is forced constant, and `i_{ℝ,ℝ}` is `Y ∧ S⁰ ≅ Y`. -/
theorem shiftDesuspensionOf_isLEC (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    [LocallyEquiconnectedSpace Y] : (shiftDesuspensionOf Y y₀).IsLEC := by
  refine ⟨fun V W h T _ t₀ f H hf hw h0 => ?_, fun V => ?_⟩
  · by_cases hV : V.1 = ⊥
    · have hpt : ∀ p, (shiftDesuspensionOf Y y₀).structureMap V W h p =
          (shiftDesuspensionOf Y y₀).base W := by
        rintro ⟨x, a⟩
        refine Subtype.ext ?_
        induction a using OnePoint.rec with
        | infty => rfl
        | coe c => exact x.2 hV
      refine ⟨f.comp ContinuousMap.fst, fun _ => rfl, fun _ => hf, fun p t => ?_⟩
      change f ((shiftDesuspensionOf Y y₀).structureMap V W h p) = H (p, t)
      rw [hpt, hf]
      exact (hw p t (Or.inl (Subtype.ext (p.1.2 hV)))).symm
    · have hV' : V.1 = ⊤ := (Ideal.eq_bot_or_top V.1).resolve_left hV
      obtain rfl : V = W := Subtype.ext (le_antisymm h (hV' ▸ le_top))
      exact sigmaCofibrant_self _ V h T t₀ f H hw h0
  · by_cases hV : V.1 = ⊥
    · exact locallyEquiconnectedSpace_of_retract (Y := Y) ⟨Subtype.val, continuous_subtype_val⟩
        ⟨fun _ => (shiftDesuspensionOf Y y₀).base V, continuous_const⟩
        fun x => Subtype.ext (x.2 hV).symm
    · exact locallyEquiconnectedSpace_of_retract (Y := Y) ⟨Subtype.val, continuous_subtype_val⟩
        ⟨(shiftDesuspensionOf_homeomorph Y y₀ V hV).symm,
          (shiftDesuspensionOf_homeomorph Y y₀ V hV).symm.continuous⟩ fun _ => rfl

/-- The shift desuspension `F_ℝ(ℝ, 0)` of the based real line is an LEC prespectrum: the level
`X_ℝ = ℝ` is LEC by the homotopy extension of `locallyEquiconnectedSpace_real`, a real gluing
across a non-open diagonal; `X_0` is a point. Σ-cofibrancy is still the basepoint case (`i_{0,ℝ}`
the inclusion of a basepoint, `i_{ℝ,ℝ}` an identification). This follows the proof of
Elmendorf–Kriz–Mandell–May, Ch. X, Lemma 4.5, printed p. 189 (pdf p. 202).
`shiftDesuspensionOf_real_adjoint_injective` uses neither LEC nor this result. Separation from
`shiftDesuspension_isLEC_prepWitness`: `not_discreteTopology_shiftDesuspensionOf_real`.
Catalogue: ht-def-lec-prespectrum. -/
theorem shiftDesuspensionOf_real_isLEC : (shiftDesuspensionOf ℝ 0).IsLEC :=
  @shiftDesuspensionOf_isLEC ℝ _ 0 locallyEquiconnectedSpace_real

/-- Each level of `F_ℝ(ℝ, 0)` is contractible: `X_0` is a point and `X_ℝ` is the real line. -/
theorem contractibleSpace_shiftDesuspensionOf_real (V : realIndexing) :
    ContractibleSpace ((shiftDesuspensionOf ℝ 0).space V) := by
  by_cases hV : V.1 = ⊥
  · have : Subsingleton ((shiftDesuspensionOf ℝ 0).space V) :=
      ⟨fun x y => Subtype.ext ((x.2 hV).trans (y.2 hV).symm)⟩
    have : Nonempty ((shiftDesuspensionOf ℝ 0).space V) := ⟨(shiftDesuspensionOf ℝ 0).base V⟩
    infer_instance
  · exact (shiftDesuspensionOf_homeomorph ℝ 0 V hV).contractibleSpace

/-- The shift desuspension `F_ℝ(ℝ, 0)` is a CW prespectrum: LEC, and each level is homotopy
equivalent to the one-point CW complex by a contraction, which at `X_ℝ = ℝ` is not a
homeomorphism. The model is contractible, so no cell of positive dimension is seen.
The definition of a CW prespectrum is Elmendorf–Kriz–Mandell–May, Ch. X, Definition 4.1(v),
printed p. 188 (pdf p. 201).
`shiftDesuspensionOf_real_adjoint_injective` uses neither LEC nor this result. Separation from
`shiftDesuspension_isCW_prepWitness`: `contractibleSpace_nontrivial_shiftDesuspensionOf_real_top`.
Catalogue: ht-def-cw-prespectrum. -/
theorem shiftDesuspensionOf_real_isCW : (shiftDesuspensionOf ℝ 0).IsCW :=
  ⟨shiftDesuspensionOf_real_isLEC, fun V => ⟨Unit, inferInstance, inferInstance,
    ⟨Topology.CWComplex.OfDiscreteClosed ⟨inferInstance⟩ isClosed_univ⟩,
    @ContractibleSpace.hequiv_unit _ _ (contractibleSpace_shiftDesuspensionOf_real V)⟩⟩

/-- A standard lemma on Σ-cofibrant prespectra, at `F_ℝ(ℝ, 0)`: it
is an inclusion prespectrum, in the sense that every adjoint structure map `X_V → Ω^{W-V} X_W` is
injective (the set-level part of being an inclusion; no embedding is claimed).
Proved directly, not from `shiftDesuspensionOf_real_isLEC`; the same holds at `F_ℝ S⁰`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, after
Definition 1.6. -/
theorem shiftDesuspensionOf_real_adjoint_injective (V W : realIndexing) (h : V.1 ≤ W.1) :
    Function.Injective ((shiftDesuspensionOf ℝ 0).adjointStructureMap V W h) := by
  intro x y hxy
  by_cases hV : V.1 = ⊥
  · exact Subtype.ext ((x.2 hV).trans (y.2 hV).symm)
  · exact Subtype.ext (congrArg (fun φ => (φ.1 (OnePoint.some 0)).1) hxy)

/-- Separation for the LEC row: the level `X_ℝ` of `F_ℝ(ℝ, 0)` is not discrete, so its LEC-ness
is not the clopen-diagonal case split; at `F_ℝ S⁰` the same level is discrete
(`discreteTopology_shiftDesuspension_top`). -/
theorem not_discreteTopology_shiftDesuspensionOf_real :
    ¬DiscreteTopology ((shiftDesuspensionOf ℝ 0).space realTop) := fun _ =>
  not_isOpen_singleton (0 : ℝ)
    (@isOpen_discrete ℝ _ shiftDesuspensionOf_real_top.discreteTopology {0})

/-- The level `X_ℝ` of `F_ℝ S⁰` is discrete: the property that
`not_discreteTopology_shiftDesuspensionOf_real` denies at `F_ℝ(ℝ, 0)` holds here. -/
theorem discreteTopology_shiftDesuspension_top :
    DiscreteTopology (shiftDesuspension.space realTop) :=
  inferInstance

/-- Separation for the CW row: the level `X_ℝ` of `F_ℝ(ℝ, 0)` is contractible and has two
points, so its homotopy equivalence with the one-point CW complex is not a homeomorphism; at
`F_ℝ S⁰` the same level is not contractible
(`not_contractibleSpace_shiftDesuspension_top`). -/
theorem contractibleSpace_nontrivial_shiftDesuspensionOf_real_top :
    ContractibleSpace ((shiftDesuspensionOf ℝ 0).space realTop) ∧
      Nontrivial ((shiftDesuspensionOf ℝ 0).space realTop) :=
  ⟨contractibleSpace_shiftDesuspensionOf_real _,
    shiftDesuspensionOf_real_top.symm.injective.nontrivial⟩

/-- The level `X_ℝ = S⁰` of `F_ℝ S⁰` is not contractible (it is discrete with two points): the
separation `contractibleSpace_nontrivial_shiftDesuspensionOf_real_top` fails at
`shiftDesuspension_isCW_prepWitness`. -/
theorem not_contractibleSpace_shiftDesuspension_top :
    ¬ContractibleSpace (shiftDesuspension.space realTop) := fun _ => by
  have hne : (⟨false, fun h => absurd h top_ne_bot⟩ : shiftDesuspension.space realTop) ≠
      ⟨true, fun _ => rfl⟩ := fun h => Bool.noConfusion (congrArg Subtype.val h)
  exact hne (PreconnectedSpace.constant (α := shiftDesuspension.space realTop) inferInstance
    continuous_id)

end CoordinateFree.LECPrep

end


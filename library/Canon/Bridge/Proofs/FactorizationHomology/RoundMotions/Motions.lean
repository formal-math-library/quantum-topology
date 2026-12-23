/-
The standard motions of round discs and the standard isotopies of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Composition
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanePaths
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Pair

/-!
# Round motions and standard isotopies

The motions of associativity and of the units, read on planes, are homotopic to the straight
isotopies between strips after the comparisons of the two halves with the half-planes; so is the
half turn to the isotopy of the braiding, by turning the comparison.

## Main results

* `FactorizationHomology.Bridge.pathClass_assocMotion`
* `FactorizationHomology.Bridge.pathClass_growRight`, `pathClass_growLeft`
* `FactorizationHomology.Bridge.pathClass_halfTurn`
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval Real

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n : ℕ}

theorem spreadConfig_compConfig (c : Canon.DiscConfiguration l m)
    (d : Canon.DiscConfiguration m n) :
    spreadConfig (compConfig c d) = (spreadConfig c).comp (spreadConfig d) := by
  refine eq_of_complexMap rfl fun i z => isPlaneEmbedding_squeeze_one.injective ?_
  rw [complexMap_comp, Function.comp_apply, complexMap_spreadConfig, complexMap_spreadConfig,
    complexMap_spreadConfig, squeeze_spreadMap ((compConfig c d).scale_ne_zero i)
      ((compConfig c d).inside i)]
  show _ = squeeze 1 (spreadMap (d.centre (c.target i)) (d.scale (c.target i)) _)
  rw [squeeze_spreadMap (d.scale_ne_zero _) (d.inside _),
    squeeze_spreadMap (c.scale_ne_zero i) (c.inside i)]
  show d.centre (c.target i) + d.scale (c.target i) * c.centre i +
    d.scale (c.target i) * c.scale i * squeeze 1 z = _
  ring

theorem comp_assoc {p : ℕ} (f : PlanesEmbedding l m) (g : PlanesEmbedding m n)
    (h : PlanesEmbedding n p) : (f.comp g).comp h = f.comp (g.comp h) :=
  PlanesEmbedding.ext' rfl rfl

theorem complexMap_besideEmbedding_first {r : ℕ} (f : PlanesEmbedding m n) (i : Fin (r + m))
    (h : (i : ℕ) < m) : complexMap (besideEmbedding r f) i = complexMap f ⟨i, h⟩ :=
  funext fun z => by simp [complexMap, besideEmbedding, h]

theorem complexMap_besideEmbedding_kept {r : ℕ} (f : PlanesEmbedding m n) (i : Fin (r + m))
    (h : ¬(i : ℕ) < m) : complexMap (besideEmbedding r f) i = id :=
  funext fun z => by simp [complexMap, besideEmbedding, h]

theorem isAxial_besideEmbedding (r : ℕ) {f : PlanesEmbedding m n} (hf : IsAxial f) :
    IsAxial (besideEmbedding r f) := by
  refine ⟨fun a b hab => ?_, fun i x => ?_, fun i x y hxy => ?_, fun i i' hi e x y => ?_⟩
  · have hab' : (a : ℕ) ≤ b := hab
    show (besideEmbedding r f).index a ≤ (besideEmbedding r f).index b
    simp only [besideEmbedding]
    split_ifs with ha hb hb
    · exact hf.index_mono (show (⟨a, ha⟩ : Fin m) ≤ ⟨b, hb⟩ from hab')
    · exact Fin.le_def.2 (by have := (f.index ⟨a, ha⟩).2; simp [firstPlace, keptPlace]; omega)
    · omega
    · exact Fin.le_def.2 (by simp [keptPlace]; omega)
  · by_cases h : (i : ℕ) < m
    · rw [complexMap_besideEmbedding_first _ i h]
      exact hf.im_eq_zero _ x
    · rw [complexMap_besideEmbedding_kept _ i h]
      simp
  · by_cases h : (i : ℕ) < m
    · simpa only [complexMap_besideEmbedding_first _ i h] using hf.strictMono _ hxy
    · simpa [complexMap_besideEmbedding_kept _ i h] using hxy
  · simp only [besideEmbedding] at e
    by_cases h : (i : ℕ) < m <;> by_cases h' : (i' : ℕ) < m
    · rw [dif_pos h, dif_pos h'] at e
      rw [complexMap_besideEmbedding_first _ i h, complexMap_besideEmbedding_first _ i' h']
      exact hf.lt_of_lt _ _ hi (firstPlace_injective e) x y
    · rw [dif_pos h, dif_neg h'] at e
      exact absurd e.symm (keptPlace_ne_firstPlace _ h' _)
    · exact absurd h' (by have : (i : ℕ) < i' := hi; omega)
    · rw [dif_neg h, dif_neg h'] at e
      exact absurd (congrArg Fin.val e) (by have : (i : ℕ) < i' := hi; simp only [keptPlace]; omega)

theorem cons_two {α : Type*} (a b : α) (f : Fin 1 → α) :
    (Fin.cons a (Fin.cons b f) : Fin 3 → α) 2 = f 0 :=
  rfl

/-- Paths of tame axial families around a square are homotopic. -/
theorem pathClass_square_of_axial {a b b' c : planes.{u} m ⟶ planes.{u} 1} (p : Path a b)
    (q : Path b c) (p' : Path a b') (q' : Path b' c) {P Q P' Q' : I → PlanesEmbedding m 1}
    (hP : IsTame P ∧ ∀ t, IsAxial (P t)) (hQ : IsTame Q ∧ ∀ t, IsAxial (Q t))
    (hP' : IsTame P' ∧ ∀ t, IsAxial (P' t)) (hQ' : IsTame Q' ∧ ∀ t, IsAxial (Q' t))
    (hp : ∀ t, p t = (P t).toHom) (hq : ∀ t, q t = (Q t).toHom)
    (hp' : ∀ t, p' t = (P' t).toHom) (hq' : ∀ t, q' t = (Q' t).toHom)
    (h : P 1 = Q 0) (h' : P' 1 = Q' 0) (h0 : P 0 = P' 0) (h1 : Q 1 = Q' 1) :
    pathClass p ≫ pathClass q = pathClass p' ≫ pathClass q' := by
  rw [← pathClass_trans, ← pathClass_trans]
  refine pathClass_eq_of_axial _ _ (hP.1.trans hQ.1 h) (hP'.1.trans hQ'.1 h')
    (transFamily_prop hP.2 hQ.2) (transFamily_prop hP'.2 hQ'.2) (fun t => ?_) (fun t => ?_)
    (by rw [transFamily_zero, transFamily_zero, h0])
    (by rw [transFamily_one, transFamily_one, h1])
  all_goals
    rw [Path.trans_apply]
    unfold transFamily
    split_ifs with ht
  · rw [hp, projIcc_of_mem]
  · rw [hq, projIcc_of_mem]
  · rw [hp', projIcc_of_mem]
  · rw [hq', projIcc_of_mem]

/-! ### Associativity -/

/-- The motion of associativity, read on planes. -/
def assocMotion (t : I) : PlanesEmbedding 3 1 :=
  spreadConfig ((Canon.DiscMotion.assoc 0).config t)

/-- The first two planes multiplied first, between the halves and the half-planes. -/
def assocStart (t : I) : PlanesEmbedding 3 1 :=
  (besideEmbedding 1 (pairFamily t)).comp (pairFamily t)

/-- Three planes moved so that the last two come first. -/
def besideRight (f : PlanesEmbedding 2 1) : PlanesEmbedding 3 2 :=
  (spreadConfig (Canon.DiscConfiguration.relabel (Canon.rotateThree 0))).comp
    ((besideEmbedding 1 f).comp
      (spreadConfig (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))))

/-- The last two planes multiplied first, between the halves and the half-planes. -/
def assocEnd (t : I) : PlanesEmbedding 3 1 :=
  (besideRight (pairFamily t)).comp (pairFamily t)

theorem complexMap_spreadConfig_relabel {r : ℕ} (τ : Equiv.Perm (Fin r)) (i : Fin r) :
    complexMap (spreadConfig (Canon.DiscConfiguration.relabel τ)) i = id := by
  rw [complexMap_spreadConfig]
  exact spreadMap_zero_one

theorem complexMap_besideRight (f : PlanesEmbedding 2 1) (i : Fin 3) :
    complexMap (besideRight f) i = ![id, complexMap f 0, complexMap f 1] i := by
  rw [besideRight, complexMap_comp, complexMap_spreadConfig_relabel, Function.comp_id,
    complexMap_comp, complexMap_spreadConfig_relabel, Function.id_comp]
  fin_cases i
  · exact complexMap_besideEmbedding_kept _ _ (by decide)
  · exact complexMap_besideEmbedding_first _ _ (by decide)
  · exact complexMap_besideEmbedding_first _ _ (by decide)

theorem index_besideRight (f : PlanesEmbedding 2 1) : (besideRight f).index = ![0, 1, 1] := by
  funext i
  fin_cases i <;>
    simp [besideRight, PlanesEmbedding.comp, spreadConfig, Canon.DiscConfiguration.relabel,
      besideEmbedding, Canon.rotateThree, Canon.swapFirst, keptPlace, firstPlace] <;> rfl

theorem isAxial_besideRight {f : PlanesEmbedding 2 1} (hf : IsAxial f) :
    IsAxial (besideRight f) := by
  refine ⟨?_, fun i x => ?_, fun i x y hxy => ?_, fun i i' hi e x y => ?_⟩
  · rw [index_besideRight]
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · rw [complexMap_besideRight]
    fin_cases i <;> simp [hf.im_eq_zero]
  · simp only [complexMap_besideRight]
    fin_cases i
    · simpa using hxy
    · exact hf.strictMono 0 hxy
    · exact hf.strictMono 1 hxy
  · rw [index_besideRight] at e
    simp only [complexMap_besideRight]
    rcases fin_three_lt hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at e
    · simp at e
    · exact hf.lt_of_lt 0 1 (by decide) (Subsingleton.elim _ _) x y

theorem isTame_assocMotion : IsTame assocMotion :=
  isTame_spreadConfig (Canon.DiscMotion.assoc 0).target_eq
    (Canon.DiscMotion.assoc 0).continuous_centre (Canon.DiscMotion.assoc 0).continuous_scale

theorem isAxial_assocMotion (t : I) : IsAxial (assocMotion t) := by
  have := t.2.1
  have := t.2.2
  refine isAxial_spreadConfig _ (fun a b _ => le_of_eq (Subsingleton.elim (α := Fin 1) _ _))
    ![((t : ℝ) - 3) / 4, (2 * (t : ℝ) - 1) / 4, (2 + (t : ℝ)) / 4]
    ![(1 + (t : ℝ)) / 4, 1 / 4, (2 - (t : ℝ)) / 4] (fun i => ?_) (fun i => ?_) (fun i => ?_)
    fun i i' h _ => ?_
  · fin_cases i <;> simp [Canon.DiscMotion.assoc]
  · fin_cases i <;> simp [Canon.DiscMotion.assoc, cons_two]
  · fin_cases i <;> simp <;> linarith
  · rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> linarith

theorem isTame_assocStart : IsTame assocStart :=
  (isTame_besideEmbedding 1 isTame_pairFamily).comp isTame_pairFamily

theorem isTame_assocEnd : IsTame assocEnd :=
  ((isTame_const _).comp ((isTame_besideEmbedding 1 isTame_pairFamily).comp (isTame_const _))).comp
    isTame_pairFamily

theorem assocMotion_zero : assocMotion 0 = assocStart 0 := by
  rw [assocMotion, config_assoc_zero, spreadConfig_compConfig, assocStart, pairFamily_zero]
  refine congrArg (PlanesEmbedding.comp · _) (spreadConfig_beside (r := 1) _
    (Canon.DiscConfiguration.pair 1) (fun i h => ?_) fun i h => ?_)
  · fin_cases i <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl⟩
  · fin_cases i <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl⟩

theorem assocStart_one : assocStart 1 = assocIsotopy 0 := by
  rw [assocStart, pairFamily_one]
  refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
  rw [complexMap_comp, Function.comp_apply, assocIsotopy, complexMap_strips, mulMap]
  fin_cases i
  · rw [complexMap_besideEmbedding_first _ _ (by decide)]
    simp [complexMap_strips, besideEmbedding, firstPlace, -Complex.ofReal_exp]
  · rw [complexMap_besideEmbedding_first _ _ (by decide)]
    simp [complexMap_strips, besideEmbedding, firstPlace, -Complex.ofReal_exp]
  · rw [complexMap_besideEmbedding_kept _ _ (by decide)]
    simp [complexMap_strips, besideEmbedding, keptPlace, -Complex.ofReal_exp]

theorem assocEnd_one : assocEnd 1 = assocIsotopy 1 := by
  rw [assocEnd, pairFamily_one]
  refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
  rw [complexMap_comp, Function.comp_apply, assocIsotopy, complexMap_strips, complexMap_besideRight,
    index_besideRight, mulMap, complexMap_strips]
  fin_cases i <;> simp [complexMap_strips, -Complex.ofReal_exp]

theorem assocMotion_one : assocMotion 1 = assocEnd 0 := by
  have e : spreadConfig (Canon.DiscConfiguration.pair 1) =
      besideEmbedding 1 (pairFamily 0) := by
    rw [pairFamily_zero]
    refine spreadConfig_beside (r := 1) _ (Canon.DiscConfiguration.pair 1) (fun i h => ?_)
      fun i h => ?_
    · fin_cases i <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl⟩
    · fin_cases i <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl⟩
  rw [assocMotion, config_assoc_one, assocEnd, besideRight]
  simp only [spreadConfig_compConfig, e, comp_assoc]
  rw [← pairFamily_zero]

/-- The motion of associativity is homotopic to the isotopy of associativity between the
comparisons of its ends. -/
theorem pathClass_assocMotion {a b b' c : planes.{u} 3 ⟶ planes.{u} 1} (p : Path a b)
    (q : Path b c) (p' : Path a b') (q' : Path b' c) (hp : ∀ t, p t = (assocMotion t).toHom)
    (hq : ∀ t, q t = (assocEnd t).toHom) (hp' : ∀ t, p' t = (assocStart t).toHom)
    (hq' : ∀ t, q' t = (assocIsotopy t).toHom) :
    pathClass p ≫ pathClass q = pathClass p' ≫ pathClass q' :=
  pathClass_square_of_axial p q p' q' ⟨isTame_assocMotion, isAxial_assocMotion⟩
    ⟨isTame_assocEnd, fun t => (isAxial_besideRight (isAxial_pairFamily t)).comp
      (isAxial_pairFamily t)⟩
    ⟨isTame_assocStart, fun t => (isAxial_besideEmbedding 1 (isAxial_pairFamily t)).comp
      (isAxial_pairFamily t)⟩
    ⟨isTame_assocIsotopy, isAxial_assocIsotopy⟩ hp hq hp' hq' assocMotion_one assocStart_one
    assocMotion_zero assocEnd_one

/-! ### Units -/

/-- The unit put on the left, between the halves and the half-planes. -/
def unitLeftStart (t : I) : PlanesEmbedding 1 1 :=
  (spreadConfig (Canon.DiscConfiguration.drop 1)).comp (pairFamily t)

/-- The unit put on the right, between the halves and the half-planes. -/
def unitRightStart (t : I) : PlanesEmbedding 1 1 :=
  (spreadConfig (Canon.DiscConfiguration.drop 1)).comp
    ((spreadConfig (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))).comp (pairFamily t))

theorem isAxial_plane {f : PlanesEmbedding 1 1} (him : ∀ x : ℝ, (complexMap f 0 x).im = 0)
    (hmono : StrictMono fun x : ℝ => (complexMap f 0 x).re) : IsAxial f where
  index_mono _ _ _ := le_of_eq (Subsingleton.elim (α := Fin 1) _ _)
  im_eq_zero i := by rwa [Subsingleton.elim i 0]
  strictMono i := by rwa [Subsingleton.elim i 0]
  lt_of_lt i i' h := absurd h (by omega)

theorem complexMap_unitLeftStart (t : I) :
    complexMap (unitLeftStart t) 0 = complexMap (pairFamily t) 1 := by
  rw [unitLeftStart, complexMap_comp, complexMap_spreadConfig]
  show complexMap (pairFamily t) 1 ∘ spreadMap 0 1 = _
  rw [spreadMap_zero_one, Function.comp_id]

theorem complexMap_unitRightStart (t : I) :
    complexMap (unitRightStart t) 0 = complexMap (pairFamily t) 0 := by
  rw [unitRightStart, complexMap_comp, complexMap_spreadConfig, complexMap_comp,
    complexMap_spreadConfig_relabel, Function.comp_id]
  show complexMap (pairFamily t) 0 ∘ spreadMap 0 1 = _
  rw [spreadMap_zero_one, Function.comp_id]

theorem isTame_unitLeftStart : IsTame unitLeftStart :=
  (isTame_const _).comp isTame_pairFamily

theorem isTame_unitRightStart : IsTame unitRightStart :=
  (isTame_const _).comp ((isTame_const _).comp isTame_pairFamily)

theorem isAxial_unitLeftStart (t : I) : IsAxial (unitLeftStart t) := by
  refine isAxial_plane (fun x => ?_) ?_ <;> rw [complexMap_unitLeftStart]
  exacts [(isAxial_pairFamily t).im_eq_zero 1 x, (isAxial_pairFamily t).strictMono 1]

theorem isAxial_unitRightStart (t : I) : IsAxial (unitRightStart t) := by
  refine isAxial_plane (fun x => ?_) ?_ <;> rw [complexMap_unitRightStart]
  exacts [(isAxial_pairFamily t).im_eq_zero 0 x, (isAxial_pairFamily t).strictMono 0]

/-- The motion that grows a half disc, read on planes. -/
def growMotion (ε : ℂ) (hε : ‖ε‖ = 1) (t : I) : PlanesEmbedding 1 1 :=
  spreadConfig ((Canon.DiscMotion.grow 0 ε hε).config t)

theorem isTame_growMotion (ε : ℂ) (hε : ‖ε‖ = 1) : IsTame (growMotion ε hε) :=
  isTame_spreadConfig (Canon.DiscMotion.grow 0 ε hε).target_eq
    (Canon.DiscMotion.grow 0 ε hε).continuous_centre (Canon.DiscMotion.grow 0 ε hε).continuous_scale

theorem isAxial_growMotion (e : ℝ) (hε : ‖(e : ℂ)‖ = 1) (t : I) :
    IsAxial (growMotion e hε t) := by
  refine isAxial_spreadConfig _ monotone_id ![e * ((1 - (t : ℝ)) / 2)] ![(1 + (t : ℝ)) / 2]
    (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i i' h => absurd h (by omega)
  · fin_cases i
    simp [Canon.DiscMotion.grow]
  · fin_cases i
    simp [Canon.DiscMotion.grow]
  · fin_cases i
    have := t.2.1
    simp
    linarith

theorem growMotion_one (ε : ℂ) (hε : ‖ε‖ = 1) :
    growMotion ε hε 1 = PlanesEmbedding.refl 1 := by
  rw [growMotion, config_grow_one]
  refine eq_of_complexMap rfl fun i z => ?_
  rw [complexMap_spreadConfig_relabel]
  simp [complexMap, PlanesEmbedding.refl]

/-- Growing the right half disc is the comparison, then the isotopy of the right half-plane
backwards. -/
theorem pathClass_growRight {a b c : planes.{u} 1 ⟶ planes.{u} 1} (p : Path a c)
    (q : Path a b) (s : Path c b) (hp : ∀ t, p t = (growMotion 1 norm_one t).toHom)
    (hq : ∀ t, q t = (unitLeftStart t).toHom)
    (hs : ∀ t, s t = (unitIsotopy .exp t).toHom) : pathClass p ≫ pathClass s = pathClass q := by
  have h := pathClass_square_of_axial p s q (Path.refl b)
    ⟨isTame_growMotion _ _, fun t => by simpa using isAxial_growMotion 1 (by simp) t⟩
    ⟨isTame_unitIsotopy _, isAxial_unitIsotopy _⟩
    ⟨isTame_unitLeftStart, isAxial_unitLeftStart⟩
    ⟨isTame_const (unitLeftStart 1), fun _ => isAxial_unitLeftStart 1⟩
    hp hs hq (fun t => by rw [Path.refl_apply, ← hq, q.target])
    ((growMotion_one _ _).trans (unitIsotopy_zero _).symm) rfl ?_ ?_
  · rwa [pathClass_refl, Category.comp_id] at h
  · rw [growMotion, config_grow_one_zero, spreadConfig_compConfig, unitLeftStart, pairFamily_zero]
  · refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
    rw [Subsingleton.elim i 0, complexMap_unitLeftStart, pairFamily_one, unitIsotopy, mulMap,
      complexMap_strips, complexMap_strips]
    simp

/-- Growing the left half disc is the comparison, then the isotopy of the left half-plane
backwards. -/
theorem pathClass_growLeft {a b c : planes.{u} 1 ⟶ planes.{u} 1} (p : Path a c)
    (q : Path a b) (s : Path c b) (hp : ∀ t, p t = (growMotion (-1) (by simp) t).toHom)
    (hq : ∀ t, q t = (unitRightStart t).toHom)
    (hs : ∀ t, s t = (unitIsotopy .negExp t).toHom) : pathClass p ≫ pathClass s = pathClass q := by
  have h := pathClass_square_of_axial p s q (Path.refl b)
    ⟨isTame_growMotion _ _, fun t => by simpa using isAxial_growMotion (-1) (by simp) t⟩
    ⟨isTame_unitIsotopy _, isAxial_unitIsotopy _⟩
    ⟨isTame_unitRightStart, isAxial_unitRightStart⟩
    ⟨isTame_const (unitRightStart 1), fun _ => isAxial_unitRightStart 1⟩
    hp hs hq (fun t => by rw [Path.refl_apply, ← hq, q.target])
    ((growMotion_one _ _).trans (unitIsotopy_zero _).symm) rfl ?_ ?_
  · rwa [pathClass_refl, Category.comp_id] at h
  · rw [growMotion, config_grow_neg_one_zero]
    simp only [spreadConfig_compConfig, unitRightStart, pairFamily_zero]
  · refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
    rw [Subsingleton.elim i 0, complexMap_unitRightStart, pairFamily_one, unitIsotopy, mulMap,
      complexMap_strips, complexMap_strips]
    simp

/-! ### The half turn -/

theorem homotopic_of_involution {X : Type*} [TopologicalSpace X] (f : C(X, X))
    (hf : ∀ x, f (f x) = x) {a b : X} {p q : Path a b}
    (h : (p.map f.continuous).Homotopic (q.map f.continuous)) : p.Homotopic q := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun x => f (H x)
           continuous_toFun := f.continuous.comp H.continuous
           map_zero_left := fun t => (congrArg f (H.apply_zero t)).trans (hf (p t))
           map_one_left := fun t => (congrArg f (H.apply_one t)).trans (hf (q t))
           prop' := fun t x hx => by
             show f (H (t, x)) = p x
             rw [H.eq_fst t hx]
             exact hf (p x) }⟩


/-- The half turn, read on planes. -/
def halfTurnMotion (t : I) : PlanesEmbedding 2 1 :=
  spreadConfig ((Canon.DiscMotion.halfTurn 0).config t)

/-- Two planes exchanged, between the halves and the half-planes. -/
def halfTurnEnd (t : I) : PlanesEmbedding 2 1 :=
  (spreadConfig (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))).comp (pairFamily t)

/-- The half turn is homotopic to the isotopy of the braiding between the comparisons of its
ends. -/
theorem pathClass_halfTurn {a b b' c : planes.{u} 2 ⟶ planes.{u} 1} (p : Path a b)
    (q : Path b c) (p' : Path a b') (q' : Path b' c) (hp : ∀ t, p t = (halfTurnMotion t).toHom)
    (hq : ∀ t, q t = (halfTurnEnd t).toHom) (hp' : ∀ t, p' t = (pairFamily t).toHom)
    (hq' : ∀ t, q' t = (braidIsotopy t).toHom) :
    pathClass p ≫ pathClass q = pathClass p' ≫ pathClass q' := by
  let K : I × I → PlanesEmbedding 2 1 := fun x =>
    (turn 2 (-(π * x.1))).comp ((pairFamily x.2).comp (turn 1 (π * x.1)))
  have hK : IsTame K :=
    (isTame_turn (by fun_prop)).comp ((isTame_pairFamily.comp_right continuous_snd).comp
      (isTame_turn (by fun_prop)))
  let ν := spreadConfig (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))
  have hνν : ∀ f : PlanesEmbedding 2 1, ν.comp (ν.comp f) = f := fun f =>
    eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
      rw [complexMap_comp, complexMap_comp, complexMap_spreadConfig_relabel,
        complexMap_spreadConfig_relabel]
      fin_cases i <;> rfl
  have h0 : ∀ s, K (0, s) = pairFamily s := fun s =>
    eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
      have hi : ∀ θ, (turn 2 θ).index i = i := fun θ => rfl
      simp [K, complexMap_comp, complexMap_turn, hi]
  have hneg : ∀ s i z, complexMap (K (1, s)) i z = -complexMap (pairFamily s) i (-z) :=
    fun s i z => by
      have hi : ∀ θ, (turn 2 θ).index i = i := fun θ => rfl
      simp [K, complexMap_comp, complexMap_turn, hi, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hax : ∀ s, IsAxial (ν.comp (K (1, s))) := fun s => by
    have e : ∀ i (x : ℝ), complexMap (ν.comp (K (1, s))) i x =
        -complexMap (pairFamily s) (![1, 0] i) ((-x : ℝ) : ℂ) := fun i x => by
      rw [complexMap_comp, Function.comp_apply, complexMap_spreadConfig_relabel, id_eq, hneg]
      fin_cases i
      · simp [ν, spreadConfig, Canon.DiscConfiguration.relabel, Canon.swapFirst]
      · simp [ν, spreadConfig, Canon.DiscConfiguration.relabel, Canon.swapFirst]
        rfl
    refine ⟨fun a b _ => le_of_eq (Subsingleton.elim (α := Fin 1) _ _), fun i x => ?_,
      fun i x y hxy => ?_, fun i i' hi _ x y => ?_⟩
    · rw [e, Complex.neg_im, (isAxial_pairFamily s).im_eq_zero, neg_zero]
    · simp only [e, Complex.neg_re, neg_lt_neg_iff]
      exact (isAxial_pairFamily s).strictMono _ (neg_lt_neg hxy)
    · obtain ⟨rfl, rfl⟩ := fin_two_lt hi
      simp only [e, Complex.neg_re, neg_lt_neg_iff]
      exact (isAxial_pairFamily s).lt_of_lt 0 1 (by decide) (Subsingleton.elim (α := Fin 1) _ _) _ _
  have hK0 : K (1, 0) = halfTurnEnd 0 := by
    show (turn 2 (-(π * (1 : I)))).comp ((pairFamily 0).comp (turn 1 (π * (1 : I)))) = _
    rw [pairFamily_zero, ← spreadConfig_halfTurn 1, config_halfTurn_one, spreadConfig_compConfig,
      halfTurnEnd, pairFamily_zero]
  have hK1 : K (1, 1) = halfTurnEnd 1 := by
    refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
    rw [hneg, halfTurnEnd, pairFamily_one, spreadConfig_relabel_swapFirst, complexMap_comp,
      Function.comp_apply]
    fin_cases i <;>
      simp [mulMap, swapMap, strips, -Complex.ofReal_exp] <;>
      simp [complexMap, planeCoords] <;> ring_nf
  -- the turned comparison is the exchanged one
  have hKc : Continuous fun x => (K x).toHom.{u} :=
    PlanesEmbedding.continuous_toHom K (K (0, 0)).index
      (fun x => funext (hK.index_eq x (0, 0))) (continuous_planesMap hK)
  let m : Path b c := ⟨⟨fun s => (K (1, s)).toHom, hKc.comp (by fun_prop)⟩,
    (congrArg PlanesEmbedding.toHom hK0).trans ((hq 0).symm.trans q.source),
    (congrArg PlanesEmbedding.toHom hK1).trans ((hq 1).symm.trans q.target)⟩
  have hmq : pathClass m = pathClass q := by
    let f : C(planes.{u} 2 ⟶ planes.{u} 1, planes.{u} 2 ⟶ planes.{u} 1) :=
      ⟨fun g => ν.toHom ≫ g, (InfinityCat.OperadicNerve.Fam.continuous_comp_hom _ _ _).comp
        (continuous_const.prodMk continuous_id)⟩
    have h := pathClass_eq_of_axial (m.map f.continuous) (q.map f.continuous)
      ((isTame_const ν).comp (hK.comp_right (φ := fun s => ((1 : I), s)) (by fun_prop)))
      isTame_pairFamily hax isAxial_pairFamily (fun s => (ν.toHom_comp (K (1, s))).symm)
      (fun s => by
        show ν.toHom ≫ q s = _
        rw [hq, ← ν.toHom_comp, halfTurnEnd, hνν])
      (by rw [hK0, halfTurnEnd, hνν]) (by rw [hK1, halfTurnEnd, hνν])
    have hinj : ∀ g : planes.{u} 2 ⟶ planes.{u} 1, f (f g) = g := fun g => by
      show ν.toHom ≫ ν.toHom ≫ g = g
      rw [← Category.assoc, ← ν.toHom_comp, show ν.comp ν = PlanesEmbedding.refl 2 from
        eq_of_complexMap (funext fun i => by fin_cases i <;> rfl) fun i z => by
          rw [complexMap_comp, complexMap_spreadConfig_relabel, complexMap_spreadConfig_relabel]
          simp [complexMap, PlanesEmbedding.refl], PlanesEmbedding.toHom_refl, Category.id_comp]
    exact pathClass_eq (homotopic_of_involution f hinj
      ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).1 h))
  have hbraid : ∀ t, q' t = (K (t, 1)).toHom := fun t => by
    rw [hq']
    show _ = ((turn 2 (-(π * t))).comp ((pairFamily 1).comp (turn 1 (π * t)))).toHom
    rw [pairFamily_one]
    rfl
  have hmotion : ∀ t, p t = (K (t, 0)).toHom := fun t => by
    rw [hp, halfTurnMotion, spreadConfig_halfTurn]
    show _ = ((turn 2 (-(π * t))).comp ((pairFamily 0).comp (turn 1 (π * t)))).toHom
    rw [pairFamily_zero]
  rw [← hmq, ← pathClass_trans, ← pathClass_trans]
  exact pathClass_eq (Canon.trans_homotopic_trans_of_square ⟨fun x => (K x).toHom, hKc⟩ p q' p' m
    hmotion hbraid (fun s => (hp' s).trans (congrArg PlanesEmbedding.toHom (h0 s).symm))
    fun _ => rfl)

end FactorizationHomology.Bridge

end

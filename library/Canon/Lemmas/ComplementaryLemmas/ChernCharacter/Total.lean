import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.Fibre

/-!
# The complex vector bundle of a locally free sheaf

The total space of the fibres of a locally free sheaf over the space of complex points is locally
trivial: over the points of an open set with a frame it is the product with a vector space.

## Main results

* `ComplementaryLemmas.ComplexBundle.isOpenEmbedding_combination`: local triviality.
* `ComplementaryLemmas.ComplexBundle.continuousSMul`: vectors are multiplied continuously.
* `ComplementaryLemmas.ComplexBundle.map`: the map of total spaces of a map of modules.
* `ComplementaryLemmas.ComplexBundle.linearForm`: maps to the structure sheaf are continuous functions.
-/

open CategoryTheory AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge Topology
  TopologicalSpace

noncomputable section

namespace ComplementaryLemmas.ComplexBundle

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of k)}
  {E F : X.Modules} {U : X.Opens}

/-- The complex points in an open set form an open set. -/
theorem isOpen_points (U : X.Opens) : IsOpen {x : X.ValuedPoints s ℂ | ⊤ ≤ x.1 ⁻¹ᵁ U} := by
  refine isOpen_generateFrom_of_mem ⟨U, 0, Set.univ, isOpen_univ, ?_⟩
  ext x
  exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩

/-- A regular function is continuous on the complex points of its open set. -/
theorem continuous_eval (f : Γ(X, U)) : Continuous
    fun x : {x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ U} => ValuedPoints.eval f x.1 x.2 := by
  refine continuous_def.2 fun O hO => isOpen_induced_iff.2 ⟨{x | ∃ h : ⊤ ≤ x.1 ⁻¹ᵁ U,
    ValuedPoints.eval (K := ℂ) f x h ∈ O}, isOpen_generateFrom_of_mem ⟨U, f, O, hO, rfl⟩, ?_⟩
  ext x
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

/-- Linear combinations of the values of sections are continuous. -/
theorem continuous_combination {n : ℕ} (e : Fin n → Γ(E, U)) :
    Continuous (combination (s := s) e) :=
  continuous_iff_coinduced_le.2 (le_iSup_of_le U (le_iSup_of_le n (le_iSup_of_le e le_rfl)))

/-- A function on the total space is continuous if it is so on linear combinations of sections. -/
theorem continuous_of_combination {T : Type*} [TopologicalSpace T] {f : ComplexBundle s E → T}
    (h : ∀ (U : X.Opens) (n : ℕ) (e : Fin n → Γ(E, U)), Continuous (f ∘ combination e)) :
    Continuous f :=
  continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun n => continuous_iSup_dom.2 fun e =>
    continuous_coinduced_dom.2 (h U n e)

variable (s) in
/-- **Functoriality.** The continuous map of the total spaces of a map of modules. -/
def map (φ : E ⟶ F) : C(ComplexBundle s E, ComplexBundle s F) where
  toFun v := ⟨v.point, ComplexFibre.map v.point φ v.vector⟩
  continuous_toFun := continuous_of_combination fun U n e => by
    have h : (fun v : ComplexBundle s E => (⟨v.point, ComplexFibre.map v.point φ v.vector⟩ :
        ComplexBundle s F)) ∘ combination e = combination fun i => φ.app U (e i) :=
      funext fun p => congrArg (mk p.1.1) <| by
        change ComplexFibre.map p.1.1 φ (∑ i, p.2 i • ComplexFibre.value p.1.2 (e i)) = _
        simp only [map_sum, map_smul, ComplexFibre.map_value]
    rw [h]
    exact continuous_combination _

/-- The values of a map to the structure sheaf on linear combinations of sections. -/
theorem functional_combination (φ : E ⟶ SheafOfModules.unit X.ringCatSheaf) {n : ℕ}
    (e : Fin n → Γ(E, U)) (p) : ComplexFibre.functional (combination (s := s) e p).point φ
      (combination e p).vector = ∑ i, p.2 i *
        ValuedPoints.eval (R := k) (X := X) (φ.app U (e i)) p.1.1 p.1.2 := by
  change ComplexFibre.functional p.1.1 φ (∑ i, p.2 i • ComplexFibre.value p.1.2 (e i)) = _
  simp only [map_sum, map_smul, ComplexFibre.functional_value, smul_eq_mul]

variable (s) in
/-- The continuous function on the total space, linear on the fibres, of a map to the structure
sheaf. -/
def linearForm (φ : E ⟶ SheafOfModules.unit X.ringCatSheaf) : C(ComplexBundle s E, ℂ) where
  toFun v := ComplexFibre.functional v.point φ v.vector
  continuous_toFun := continuous_of_combination fun U n e => by
    have h : (fun v : ComplexBundle s E => ComplexFibre.functional v.point φ v.vector) ∘
        combination e = _ := funext (functional_combination φ e)
    rw [h]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
      ((continuous_eval _).comp continuous_fst)

/-- Linear combinations of sections in the coordinates of a frame. -/
theorem combination_eq {r n : ℕ} {e : Fin r → Γ(E, U)} {V : X.Opens} {d : Fin n → Γ(E, V)}
    {c : Fin n → Fin r → Γ(X, V ⊓ U)}
    (hc : ∀ j, frameMap E e inf_le_right (c j) = E.res inf_le_left (d j)) {x : X.ValuedPoints s ℂ}
    (hV : ⊤ ≤ x.1 ⁻¹ᵁ V) (hU : ⊤ ≤ x.1 ⁻¹ᵁ U) (h : ⊤ ≤ x.1 ⁻¹ᵁ (V ⊓ U)) (a : Fin n → ℂ) :
    combination d (⟨x, hV⟩, a) =
      combination e (⟨x, hU⟩, fun i => ∑ j, a j * ValuedPoints.eval (c j i) x h) := by
  refine congrArg (mk x) ?_
  have hd (j : Fin n) : ComplexFibre.value (s := s) hV (d j) =
      ∑ i, ValuedPoints.eval (c j i) x h • ComplexFibre.value hU (e i) := by
    refine (Modules.pullbackSection_res E h inf_le_left (d j)).symm.trans ?_
    rw [← hc, frameMap, map_sum]
    refine Finset.sum_congr rfl fun i _ => (ComplexFibre.value_smul x h (c j i) _).trans ?_
    exact congrArg (_ • ·) (Modules.pullbackSection_res E h inf_le_right (e i))
  simp only [hd, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

/-- **Local triviality**: over the points of an open set with a frame the total space is a
product. -/
theorem isOpenEmbedding_combination [E.IsQuasicoherent] {r : ℕ} {e : Fin r → Γ(E, U)}
    (he : IsFrame E e) : IsOpenEmbedding (combination (s := s) e) := by
  have hinj : Function.Injective (combination (s := s) e) := by
    rintro ⟨⟨x, hx⟩, a⟩ ⟨⟨y, hy⟩, b⟩ hab
    obtain rfl : x = y := congrArg point hab
    refine Prod.ext rfl ((ComplexFibre.bijective_frame x he hx).1 ?_)
    exact eq_of_heq (mk.inj hab).2
  refine .of_continuous_injective_isOpenMap (continuous_combination e) hinj fun O hO => ?_
  refine isOpen_iSup_iff.2 fun V => isOpen_iSup_iff.2 fun n => isOpen_iSup_iff.2 fun d =>
    isOpen_coinduced.2 ?_
  choose c hc using fun j => (he (V ⊓ U) inf_le_right).2 (E.res inf_le_left (d j))
  let W := {x : X.ValuedPoints s ℂ | ⊤ ≤ x.1 ⁻¹ᵁ (V ⊓ U)}
  have hWV : W ⊆ {x | ⊤ ≤ x.1 ⁻¹ᵁ V} := fun x hx y hy => (hx hy).1
  have hWU : W ⊆ {x | ⊤ ≤ x.1 ⁻¹ᵁ U} := fun x hx y hy => (hx hy).2
  let g : W × (Fin n → ℂ) → {x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ U} × (Fin r → ℂ) :=
    fun p => (Set.inclusion hWU p.1, fun i => ∑ j, p.2 j * ValuedPoints.eval (c j i) p.1.1 p.1.2)
  have hg : Continuous g := ((continuous_inclusion hWU).comp continuous_fst).prodMk <|
    continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul
        ((continuous_eval (c j i)).comp continuous_fst)
  let j : W × (Fin n → ℂ) → {x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ V} × (Fin n → ℂ) :=
    Prod.map (Set.inclusion hWV) id
  have hj : IsOpenMap j := ((isOpen_points _).isOpenMap_inclusion hWV).prodMap IsOpenMap.id
  have key (p) : combination d (j p) = combination e (g p) :=
    combination_eq hc (hWV p.1.2) (hWU p.1.2) p.1.2 p.2
  suffices combination d ⁻¹' (combination e '' O) = j '' (g ⁻¹' O) from
    this ▸ hj _ (hO.preimage hg)
  ext ⟨⟨x, hx⟩, a⟩
  constructor
  · rintro ⟨q, hq, h⟩
    obtain rfl : q.1.1 = x := congrArg point h
    let p : W × (Fin n → ℂ) := (⟨q.1.1, fun y hy => ⟨hx hy, q.1.2 hy⟩⟩, a)
    refine ⟨p, ?_, rfl⟩
    rwa [Set.mem_preimage, hinj ((key p).symm.trans h.symm)]
  · rintro ⟨p, hp, h⟩
    exact ⟨g p, hp, (key p).symm.trans (congrArg _ h)⟩

theorem smul_combination {n : ℕ} (e : Fin n → Γ(E, U)) (a : ℂ) (p) :
    a • combination (s := s) e p = combination e (p.1, a • p.2) := by
  refine congrArg (mk p.1.1) ?_
  change a • ∑ i, p.2 i • ComplexFibre.value p.1.2 (e i) = _
  simp only [Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

/-- A vector at a point of an open set with a frame is a combination of the frame. -/
theorem exists_combination_eq [E.IsQuasicoherent] {r : ℕ} {e : Fin r → Γ(E, U)} (he : IsFrame E e)
    {v : ComplexBundle s E} (h : ⊤ ≤ v.point.1 ⁻¹ᵁ U) : ∃ p, combination e p = v :=
  have ⟨a, ha⟩ := (ComplexFibre.bijective_frame v.point he h).2 v.vector
  ⟨(⟨v.point, h⟩, a), congrArg (mk v.point) ha⟩

/-- The vectors of a locally free sheaf are multiplied continuously by numbers. -/
theorem continuousSMul {r : ℕ} (hE : E.IsLocallyFreeOfRank r) :
    ContinuousSMul ℂ (ComplexBundle s E) := by
  have := hE.isVectorBundle.isQuasicoherent
  refine ⟨continuous_iff_continuousAt.2 fun ⟨a, v⟩ => ?_⟩
  obtain ⟨U, hU, e, he⟩ := exists_frame_fin hE (v.point.1 (IsLocalRing.closedPoint ℂ))
  obtain ⟨b, rfl⟩ := exists_combination_eq he fun y _ => by
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  have hid : IsOpenEmbedding (id : ℂ → ℂ) := .id
  refine (hid.prodMap (isOpenEmbedding_combination he)).continuousAt_iff (x := (a, b)).1
    (Continuous.continuousAt ?_)
  have h : (fun p : ℂ × ComplexBundle s E => p.1 • p.2) ∘ Prod.map id (combination e) =
      fun p => combination e (p.2.1, p.1 • p.2.2) := funext fun p => smul_combination e p.1 p.2
  rw [h]
  exact (continuous_combination e).comp (by fun_prop)

end ComplementaryLemmas.ComplexBundle

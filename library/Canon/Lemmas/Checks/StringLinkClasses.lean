/-
The link-homotopy classes of string links over the disc are those of all embedded arcs.
-/
import Canon.Lemmas.LinkHomotopy.Insertion.EscapeArc
import Canon.Lemmas.LinkHomotopy.Markov.Classes
import Canon.Lemmas.LinkHomotopy.Splitting.Semidirect

/-!
# Embedded arcs in the cylinder up to link homotopy

A string link embeds `n` intervals in the cylinder `D² × [0, 1]` with given ends.  Those of the
library are smooth and vertical near both ends; here any topological embedding is allowed.  Up to
link homotopy the two notions agree, and erasing strands of embedded arcs is the homomorphism of
the library.

## Main definitions

* `Checks.StringLinkClasses.IsArcs p L`: the curves `L` embed `n` intervals in the cylinder.
* `Checks.StringLinkClasses.arcsClass`: the class of such curves in `DiscStringLink.HomotopyClass`.

## Main results

* `Checks.StringLinkClasses.existsUnique_arcsClass`: the classes of the library are those of all
  embedded arcs, in exactly one way.
* `Checks.StringLinkClasses.arcsClass_comp`: erasing strands of embedded arcs.
* `Checks.StringLinkClasses.exists_split`: the classes split over those with one strand erased.
-/

open Set DiscStringLink

noncomputable section

namespace Checks.StringLinkClasses

variable {n m : ℕ}

/-- On the parameter interval `[0, 1]` the curves `L i` embed `n` intervals in the cylinder
`D² × [0, 1]`, the `i`-th from `(p i, 0)` to `(p i, 1)`. -/
structure IsArcs (p : Fin n → ℂ) (L : Fin n → ℝ → ℂ × ℝ) : Prop where
  continuousOn : ∀ i, ContinuousOn (L i) (Icc 0 1)
  mem_cylinder : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, L i s ∈ cylinder
  eq_ends : ∀ i, L i 0 = (p i, 0) ∧ L i 1 = (p i, 1)
  eq_of_eq : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, L i s = L j t → i = j ∧ s = t

/-- The points of the cylinder that do not lie over a point `p i` move towards the middle level
while `t` runs from `0` to `1`. -/
def push (p : Fin n → ℂ) (t : ℝ) (x : ℂ × ℝ) : ℂ × ℝ :=
  (x.1, x.2 + t * min 1 (Metric.infDist x.1 (range p)) / 2 * (1 / 2 - x.2))

/-- At each time between `0` and `1` different points are pushed to different points. -/
theorem push_injective (p : Fin n → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (push p t) := by
  intro x y h
  obtain ⟨h1, h2⟩ : x.1 = y.1 ∧
      x.2 + t * min 1 (Metric.infDist x.1 (range p)) / 2 * (1 / 2 - x.2) =
        y.2 + t * min 1 (Metric.infDist y.1 (range p)) / 2 * (1 / 2 - y.2) := Prod.ext_iff.1 h
  rw [← h1] at h2
  have h0 : 0 ≤ min 1 (Metric.infDist x.1 (range p)) := le_min zero_le_one Metric.infDist_nonneg
  have h3 : t * min 1 (Metric.infDist x.1 (range p)) ≤ 1 :=
    mul_le_one₀ ht.2 h0 (min_le_left _ _)
  refine Prod.ext h1 ?_
  have h4 : (x.2 - y.2) * (1 - t * min 1 (Metric.infDist x.1 (range p)) / 2) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5 <;> linarith

/-- The push is continuous in the time and the point together. -/
theorem continuous_push (p : Fin n → ℂ) : Continuous fun w : ℝ × ℂ × ℝ => push p w.1 w.2 := by
  have h : Continuous fun w : ℝ × ℂ × ℝ => Metric.infDist w.2.1 (range p) :=
    (Metric.continuous_infDist_pt _).comp (by fun_prop)
  unfold push
  fun_prop

variable {p : Fin n ↪ openDisc} {L : Fin n → ℝ → ℂ × ℝ}

/-- **Embedded arcs are link-homotopic to a string link** that is smooth and vertical near both
ends. -/
theorem exists_linkHomotopic (hL : IsArcs (centres p) L) :
    ∃ γ : DiscStringLink p, LinkHomotopic (centres p) L γ.curve := by
  let d : ℂ → ℝ := fun z => min 1 (Metric.infDist z (range (centres p)))
  have hd0 : ∀ z, 0 ≤ d z := fun z => le_min zero_le_one Metric.infDist_nonneg
  have hends : ∀ i t, push (centres p) t (centres p i, 0) = (centres p i, 0) ∧
      push (centres p) t (centres p i, 1) = (centres p i, 1) := fun i t => by
    simp [push, Metric.infDist_zero_of_mem (mem_range_self i)]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cylinder, push (centres p) t x ∈ cylinder :=
    fun t ht x hx => by
      have h1 : t * d x.1 ≤ 1 := mul_le_one₀ ht.2 (hd0 _) (min_le_left _ _)
      have h0 : 0 ≤ t * d x.1 := mul_nonneg ht.1 (hd0 _)
      refine ⟨hx.1, ?_, ?_⟩ <;> simp only [push] <;> nlinarith [hx.2.1, hx.2.2]
  -- after the push the arcs meet the two faces only at their ends
  have hstrict : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 0 → s ≠ 1 →
      (push (centres p) 1 (L i s)).2 ∈ Ioo (0 : ℝ) 1 := fun i s hs h0 h1 => by
    have hx := (hL.mem_cylinder i s hs).2
    have hd1 : d (L i s).1 ≤ 1 := min_le_left _ _
    rcases (hd0 (L i s).1).eq_or_lt with h | h
    · obtain ⟨j, hj⟩ : (L i s).1 ∈ range (centres p) := by
        by_contra hn
        refine h.not_lt (lt_min zero_lt_one ?_)
        exact ((finite_range _).isClosed.notMem_iff_infDist_pos ⟨_, mem_range_self i⟩).1 hn
      have e0 : (L i s).2 ≠ 0 := fun e => h0 (hL.eq_of_eq i j s hs 0 (by simp)
        (((hL.eq_ends j).1.trans (Prod.ext hj e.symm)).symm)).2
      have e1 : (L i s).2 ≠ 1 := fun e => h1 (hL.eq_of_eq i j s hs 1 (by simp)
        (((hL.eq_ends j).2.trans (Prod.ext hj e.symm)).symm)).2
      have e : (push (centres p) 1 (L i s)).2 = (L i s).2 := by
        show _ + 1 * d (L i s).1 / 2 * _ = _
        rw [← h]
        ring
      rw [e]
      exact ⟨hx.1.lt_of_ne' e0, hx.2.lt_of_ne e1⟩
    · constructor <;> simp only [push] <;> nlinarith [hx.1, hx.2]
  let c : LinkHomotopy.Config (centres p) :=
    { path := fun i =>
        { toFun := fun s => push (centres p) 1 (L i s)
          continuous_toFun := (continuous_push _).comp (continuous_const.prodMk
            (continuousOn_iff_continuous_domRestrict.1 (hL.continuousOn i)))
          source' := (congrArg _ (hL.eq_ends i).1).trans (hends i 1).1
          target' := (congrArg _ (hL.eq_ends i).2).trans (hends i 1).2 }
      mem := fun i s => hmem 1 (by simp) _ (hL.mem_cylinder i s s.2)
      height_mem := fun i s h0 h1 => hstrict i s s.2 (fun e => h0 (Subtype.ext e))
        fun e => h1 (Subtype.ext e)
      path_ne := fun i j hij s t h =>
        hij (hL.eq_of_eq i j s s.2 t t.2 (push_injective _ (by simp) h)).1 }
  have hc : LinkHomotopic (centres p) L c.curve := by
    refine ⟨fun i w => push (centres p) w.1 (L i w.2), fun i => ?_,
      fun i t ht s hs => hmem t ht _ (hL.mem_cylinder i s hs), fun i t _ => ?_, fun i s hs => ?_,
      fun t ht i j hij s hs s' hs' h =>
        hij (hL.eq_of_eq i j s hs s' hs' (push_injective _ ht h)).1⟩
    · exact (continuous_push _).comp_continuousOn (continuousOn_fst.prodMk
        ((hL.continuousOn i).comp continuousOn_snd fun w hw => hw.2))
    · exact ⟨(congrArg _ (hL.eq_ends i).1).trans (hends i t).1,
        (congrArg _ (hL.eq_ends i).2).trans (hends i t).2⟩
    · exact ⟨by simp [push], (Path.extend_apply (c.path i) hs).symm⟩
  obtain ⟨γ, hγ⟩ := LinkHomotopy.exists_discStringLink_homotopic c
  obtain ⟨H, h, hm, he, hs, hd⟩ := hc.trans hγ
  exact ⟨γ, H, h, hm, he, fun i s hs' =>
    ⟨(hs i s hs').1, (hs i s hs').2.trans (Path.extend_apply _ hs')⟩, hd⟩

/-- The strings of a string link are embedded arcs. -/
theorem isArcs_curve (γ : DiscStringLink p) : IsArcs (centres p) γ.curve where
  continuousOn i := (γ.continuous_curve i).continuousOn
  mem_cylinder i _ := γ.curve_mem_cylinder i
  eq_ends i := ⟨γ.curve_zero i, γ.curve_one i⟩
  eq_of_eq _ _ _ _ _ _ h := γ.eq_of_eq (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h)

/-- The class of embedded arcs up to link homotopy. -/
def arcsClass (hL : IsArcs (centres p) L) : HomotopyClass p :=
  HomotopyClass.mk (exists_linkHomotopic hL).choose

/-- The class of embedded arcs is that of `γ` exactly when they are link-homotopic to `γ`. -/
theorem arcsClass_eq_mk_iff (hL : IsArcs (centres p) L) (γ : DiscStringLink p) :
    arcsClass hL = HomotopyClass.mk γ ↔ LinkHomotopic (centres p) L γ.curve := by
  have h := (exists_linkHomotopic hL).choose_spec
  exact HomotopyClass.mk_eq_mk_iff.trans ⟨h.trans, h.symm.trans⟩

/-- **The classes of string links are those of all embedded arcs**: there is exactly one map from
embedded arcs to the classes that takes a string link to its class and is constant up to link
homotopy.  It is onto, and its fibres are the link-homotopy classes. -/
theorem existsUnique_arcsClass (p : Fin n ↪ openDisc) :
    ∃! Φ : {L // IsArcs (centres p) L} → HomotopyClass p,
      Function.Surjective Φ ∧ (∀ L L', Φ L = Φ L' ↔ LinkHomotopic (centres p) L.1 L'.1) ∧
        ∀ γ, Φ ⟨γ.curve, isArcs_curve γ⟩ = HomotopyClass.mk γ := by
  refine ⟨fun L => arcsClass L.2, ⟨fun a => ?_, fun L L' => ?_, fun γ =>
    (arcsClass_eq_mk_iff _ γ).2 (linkHomotopic_refl γ)⟩, fun Φ h => funext fun L => ?_⟩
  · obtain ⟨γ, rfl⟩ := a.exists_mk_eq
    exact ⟨⟨_, isArcs_curve γ⟩, (arcsClass_eq_mk_iff _ γ).2 (linkHomotopic_refl γ)⟩
  · obtain ⟨γ, hγ⟩ := exists_linkHomotopic L'.2
    show arcsClass L.2 = arcsClass L'.2 ↔ _
    rw [(arcsClass_eq_mk_iff L'.2 γ).2 hγ, arcsClass_eq_mk_iff]
    exact ⟨fun h => h.trans hγ.symm, fun h => h.trans hγ⟩
  · obtain ⟨γ, hγ⟩ := exists_linkHomotopic L.2
    show _ = arcsClass L.2
    rw [(arcsClass_eq_mk_iff L.2 γ).2 hγ, ← h.2.2]
    exact (h.2.1 _ _).2 hγ

/-! ### Erasing strands -/

/-- Some of several embedded arcs are embedded arcs. -/
theorem IsArcs.comp (hL : IsArcs (centres p) L) (f : Fin m ↪ Fin n) :
    IsArcs (centres (f.trans p)) fun i => L (f i) where
  continuousOn i := hL.continuousOn (f i)
  mem_cylinder i := hL.mem_cylinder (f i)
  eq_ends i := hL.eq_ends (f i)
  eq_of_eq _ _ s hs t ht h := (hL.eq_of_eq _ _ s hs t ht h).imp (fun e => f.injective e) id

/-- **Erasing strands** of embedded arcs is the homomorphism of the library on their classes. -/
theorem arcsClass_comp (hL : IsArcs (centres p) L) (f : Fin m ↪ Fin n) :
    arcsClass (hL.comp f) = HomotopyClass.sublinkHom f (arcsClass hL) := by
  obtain ⟨γ, hγ⟩ := exists_linkHomotopic hL
  rw [(arcsClass_eq_mk_iff hL γ).2 hγ, HomotopyClass.sublinkHom_mk, arcsClass_eq_mk_iff]
  obtain ⟨H, hc, hm, he, hs, hd⟩ := hγ
  exact ⟨fun i => H (f i), fun _ => hc _, fun _ => hm _, fun _ => he _, fun _ => hs _,
    fun t ht i j hij => hd t ht _ _ fun e => hij (f.injective e)⟩

/-- **Erasing one strand splits**: the group of the classes is the semidirect product of the kernel
of erasing the `i`-th strand with the group of the classes of the other strands. -/
theorem exists_split (p : Fin (n + 1) ↪ openDisc) (i : Fin (n + 1)) :
    ∃ (φ : (HomotopyClass (i.succAboveEmb.trans p))ˣ →*
        MulAut (Units.map (HomotopyClass.sublinkHom (p := p) i.succAboveEmb)).ker)
      (Ψ : SemidirectProduct _ _ φ ≃* HomotopyClass p),
      (∀ a, Ψ (.inl a) = a.1) ∧ ∀ a, HomotopyClass.sublinkHom i.succAboveEmb (Ψ a) = a.right := by
  obtain ⟨α, hα⟩ := LinkHomotopy.exists_isEscapeArc p i
  obtain ⟨s, -, hs⟩ := LinkHomotopy.exists_insertionHom hα
  let θ := (Units.coeHom (HomotopyClass p)).comp
    (Units.map (HomotopyClass.sublinkHom i.succAboveEmb)).ker.subtype
  have hker : ∀ x, HomotopyClass.sublinkHom i.succAboveEmb x = 1 ↔ x ∈ range θ := fun x => by
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := LinkHomotopy.isUnit_homotopyClass x
      exact ⟨⟨u, Units.ext hx⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact congrArg Units.val u.2
  obtain ⟨φ, Ψ, h1, h2⟩ := LinkHomotopy.exists_semidirect LinkHomotopy.isUnit_homotopyClass
    _ s hs θ (Units.val_injective.comp Subtype.val_injective) hker
  refine ⟨φ, Ψ, h1, fun a => ?_⟩
  rw [← SemidirectProduct.inl_left_mul_inr_right a, map_mul, map_mul, h1, h2, hs,
    (hker _).2 ⟨_, rfl⟩, one_mul]
  simp

end Checks.StringLinkClasses

end

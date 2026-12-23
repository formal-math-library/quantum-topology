/-
Tests for the monoid of link-homotopy classes of string links over the disc.
-/
import Canon.Knot.DiscStringLink.HomotopyClass
import Canon.Knot.DiscStringLink.Sanity
import Canon.Knot.DiscStringLink.Splitting.Sanity
import Canon.Lemmas.Knot.DiscStringLink.Sublink
import Canon.Lemmas.Knot.DiscStringLink.TwoStrings
import Canon.Lemmas.LinkHomotopy.Insertion.EscapeArc
import Canon.Lemmas.LinkHomotopy.Insertion.Section
import Canon.Lemmas.LinkHomotopy.Splitting.Iterated

/-!
# Tests for the classes of string links up to link homotopy

The main example is the twist of two strings: its class is invertible and is not the unit.
Deleting any string is a homomorphism with a right inverse, on isotopy classes and on link-homotopy
classes.
-/

noncomputable section

namespace DiscStringLink.ClassSanity

open Set DiscStringLink.Sanity
open scoped Manifold ContDiff

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-! ### The monoid of classes -/

/-- Property. Two string links have the same class exactly when they are link-homotopic. -/
theorem mk_eq_iff (γ γ' : DiscStringLink p) :
    HomotopyClass.mk γ = HomotopyClass.mk γ' ↔
      LinkHomotopic (fun i => (p i : ℂ)) γ.curve γ'.curve :=
  HomotopyClass.mk_eq_mk_iff

/-- Property. Every class is the class of a string link. -/
theorem mk_surjective : Function.Surjective (HomotopyClass.mk (p := p)) :=
  HomotopyClass.exists_mk_eq

/-- Value. There is only one class of string links with one string. -/
theorem subsingleton_one (q : Fin 1 ↪ openDisc) : Subsingleton (HomotopyClass q) :=
  ⟨fun a b => by
    obtain ⟨γ, rfl⟩ := mk_surjective a
    obtain ⟨δ, rfl⟩ := mk_surjective b
    exact (mk_eq_iff γ δ).2 (linkHomotopic_one (γ.continuous_curve 0).continuousOn
      (δ.continuous_curve 0).continuousOn (fun _ hs => curve_mem_cylinder _ 0 hs)
      (fun _ hs => curve_mem_cylinder _ 0 hs) ⟨curve_zero _ 0, curve_one _ 0⟩
      ⟨curve_zero _ 0, curve_one _ 0⟩)⟩

/-- Value. With two strings there is more than one class: the class of the twist is not the
unit. -/
theorem twist_ne_one : HomotopyClass.mk twist ≠ 1 := mk_twist_ne_one

/-- Value. The unit is the class of the vertical strings. -/
theorem one_eq (γ : DiscStringLink p) (h : ∀ i s, γ.curve i s = ((p i : ℂ), s)) :
    HomotopyClass.mk γ = 1 :=
  congrArg HomotopyClass.mk (Clasper.VerticalStringLink.ext
    (γ := γ) (γ' := trivial p) (fun i s => Subtype.ext (congrArg Prod.fst (h i s)))
    fun i s => congrArg Prod.snd (h i s))

/-- Value. In a product the first factor lies below. -/
theorem mul_eq (γ δ L : DiscStringLink p)
    (lower : ∀ i s, s ≤ 1 / 2 → L.curve i s = ((γ.curve i (2 * s)).1, (γ.curve i (2 * s)).2 / 2))
    (upper : ∀ i s, 1 / 2 < s →
      L.curve i s = ((δ.curve i (2 * s - 1)).1, 1 / 2 + (δ.curve i (2 * s - 1)).2 / 2)) :
    HomotopyClass.mk γ * HomotopyClass.mk δ = HomotopyClass.mk L := by
  have e : ∀ i s, (γ.stack δ).curve i s = L.curve i s := fun i s => by
    rw [curve_stack]
    split_ifs with h
    · exact (lower i s h).symm
    · exact (upper i s (not_le.1 h)).symm
  exact congrArg HomotopyClass.mk (Clasper.VerticalStringLink.ext (γ := γ.stack δ) (γ' := L)
    (fun i s => Subtype.ext (congrArg Prod.fst (e i s))) fun i s => congrArg Prod.snd (e i s))

/-- The twist run in the negative sense. -/
def untwist : DiscStringLink twistPts :=
  ofHorizontal twistPts
    ![fun _ => twistPts 0, fun t => discPt (twistCurve (1 - t)) (by rw [norm_twistCurve]; norm_num)]
    (fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_twistCurve.comp (contDiff_const.sub contDiff_id))
    (fun i t h => by
      fin_cases i
      · rfl
      · exact Subtype.ext (twistCurve_of_ends (h.symm.imp (fun h => by linarith) fun h => by linarith)))
    (fun i j t h => by
      have hne : twistCurve (1 - t) ≠ 0 := fun e => by
        have := norm_twistCurve (1 - t)
        rw [e, norm_zero] at this
        norm_num at this
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val h).symm hne
      · exact absurd (congrArg Subtype.val h) hne
      · rfl)

/-- Value. The twist and the twist in the negative sense are inverse to one another below. -/
theorem twist_mul_untwist : HomotopyClass.mk twist * HomotopyClass.mk untwist = 1 := by
  rw [HomotopyClass.mk_mul_mk, HomotopyClass.one_def, HomotopyClass.mk_eq_mk_iff]
  let θ : ℝ → ℝ := fun s => twistAngle (2 * min s (1 - s))
  have hθ : Continuous θ :=
    (continuous_const.mul TorusStrand.contDiff_ramp.continuous).comp (by fun_prop)
  let z : ℝ × ℝ → ℂ := fun w => 1 / 2 * Circle.exp ((1 - w.1) * θ w.2)
  have hz : ∀ w, ‖z w‖ = 1 / 2 := fun w => by
    simp only [z, norm_mul, Circle.norm_coe, mul_one]; norm_num
  have hends : ∀ s, s = 0 ∨ s = 1 → θ s = 0 := by
    rintro s (rfl | rfl) <;> simp [θ, twistAngle, TorusStrand.ramp_of_le]
  have hu : ∀ t, untwist.curve 1 t = (twistCurve (1 - t), t) := fun _ => rfl
  have hu0 : ∀ t, untwist.curve 0 t = (0, t) := fun _ => rfl
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, (twist.stack untwist).curve 1 s = (z (0, s), s) ∧
      (twist.stack untwist).curve 0 s = (0, s) := fun s _ => by
    rw [curve_stack, curve_stack]
    split_ifs with h
    · rw [curve_twist_one, curve_twist_zero]
      simp only [z, θ, twistCurve, sub_zero, one_mul, min_eq_left (by linarith : s ≤ 1 - s)]
      exact ⟨Prod.ext rfl (by ring), Prod.ext rfl (by ring)⟩
    · rw [hu, hu0]
      simp only [z, θ, twistCurve, sub_zero, one_mul, min_eq_right (by linarith : 1 - s ≤ s),
        show 1 - (2 * s - 1) = 2 * (1 - s) by ring]
      exact ⟨Prod.ext rfl (by ring), Prod.ext rfl (by ring)⟩
  refine ⟨![fun w => (0, w.2), fun w => (z w, w.2)], fun i => ?_, fun i t ht s hs => ?_,
    fun i t ht => ?_, fun i s hs => ?_, fun t ht i j hij s hs s' hs' e => ?_⟩
  · fin_cases i
    · exact (continuous_const.prodMk continuous_snd).continuousOn
    · exact ((continuous_const.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp
        ((continuous_const.sub continuous_fst).mul (hθ.comp continuous_snd))))).prodMk
        continuous_snd).continuousOn
  · fin_cases i
    · exact ⟨by simp, hs⟩
    · exact ⟨mem_closedBall_zero_iff.2 ((hz (t, s)).trans_le (by norm_num)), hs⟩
  · fin_cases i
    · exact ⟨rfl, rfl⟩
    · simp [z, centres, twistPts_one, hends]
  · fin_cases i
    · exact ⟨(h0 s hs).2.symm, rfl⟩
    · exact ⟨(h0 s hs).1.symm, by simp [z, curve_trivial, twistPts_one]⟩
  · have hne : ∀ w, z w ≠ 0 := fun w h => by
      have := hz w
      rw [h, norm_zero] at this
      norm_num at this
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hne _ (congrArg Prod.fst e).symm
    · exact hne _ (congrArg Prod.fst e)
    · exact hij rfl

/-- Value. With two strings the classes form an infinite cyclic group. -/
theorem homotopyClass_two (q : Fin 2 ↪ openDisc) :
    Nonempty (HomotopyClass q ≃* Multiplicative ℤ) := by
  obtain ⟨Q, hQ, φ, h1, ⟨Ψ⟩⟩ := LinkHomotopy.isIterated_homotopyClass q
  have : Subsingleton Q := LinkHomotopy.subsingleton_of_isIterated_one h1
  obtain ⟨r⟩ := LinkHomotopy.nonempty_reducedFreeGroup_one_equiv
  exact ⟨Ψ.trans (MulEquiv.trans
    { toFun := fun x => x.1
      invFun := fun a => ⟨a, 1⟩
      left_inv := fun x => SemidirectProduct.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      map_mul' := fun x y => by simp [Subsingleton.elim x.2 1] } r)⟩

/-- Value. The class of the twist generates the classes of two strings: an isomorphism with the
integers takes it to `1`.  So its powers are distinct. -/
theorem mk_twist_generates :
    (∃ Φ : HomotopyClass twistPts ≃* Multiplicative ℤ,
      Φ (HomotopyClass.mk twist) = Multiplicative.ofAdd 1) ∧
    Function.Injective fun k : ℕ => HomotopyClass.mk twist ^ k :=
  ⟨exists_twoStrings_mulEquiv, mk_twist_pow_injective⟩

/-- Non-example. The class is not determined by the classes of the two-string sublinks: over any
three points there is a class other than the unit all of whose two-string sublinks are
trivial. -/
theorem exists_ne_one_sublinks_trivial (p : Fin 3 ↪ openDisc) :
    ∃ κ : HomotopyClass p, κ ≠ 1 ∧
      ∀ f : Fin 2 ↪ Fin 3, HomotopyClass.sublinkHom f κ = 1 := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : HomotopyClass p, x * y ≠ y * x := by
    simpa only [not_forall] using
      SplittingSanity.not_commutative_three (LinkHomotopy.isIterated_homotopyClass p)
  obtain ⟨u, rfl⟩ := LinkHomotopy.isUnit_homotopyClass x
  obtain ⟨v, rfl⟩ := LinkHomotopy.isUnit_homotopyClass y
  refine ⟨↑(u * v * u⁻¹ * v⁻¹), fun h => hxy ?_, fun f => ?_⟩
  · have h' : u * v * u⁻¹ * v⁻¹ = 1 := Units.ext h
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h'
    exact congrArg Units.val h'
  · obtain ⟨r⟩ := homotopyClass_two (f.trans p)
    apply r.injective
    rw [map_one]
    show ((r.toMonoidHom.comp (HomotopyClass.sublinkHom f)).comp (Units.coeHom _))
      (u * v * u⁻¹ * v⁻¹) = 1
    simp only [map_mul, map_inv]
    exact mul_inv_eq_one.2 (mul_inv_eq_iff_eq_mul.2 (mul_comm _ _))

/-! ### Deleting strings -/

/-- Property. Keeping some strings and then some of those is keeping those. -/
theorem sublinkHom_sublinkHom {m l : ℕ} (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin m)
    (a : HomotopyClass p) :
    HomotopyClass.sublinkHom g (HomotopyClass.sublinkHom f a) =
      HomotopyClass.sublinkHom (g.trans f) a := by
  obtain ⟨γ, rfl⟩ := mk_surjective a
  rfl

/-- Property. Erasing strands is a homomorphism of the monoids of isotopy classes, and it
induces the deletion on the classes up to link homotopy, which is the only map so induced. -/
theorem sublinkHom_induced {m : ℕ} (f : Fin m ↪ Fin n) :
    ∃ (F : Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) →*
        Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (f.trans p)))
      (π : Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) →* HomotopyClass p)
      (π' : Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (f.trans p)) →*
        HomotopyClass (f.trans p)),
      Function.Surjective π ∧ Function.Surjective π' ∧
      (∀ γ : DiscStringLink p, π (Clasper.StringLinkClass.mk γ) = HomotopyClass.mk γ ∧
        F (Clasper.StringLinkClass.mk γ) = Clasper.StringLinkClass.mk (γ.sublink f)) ∧
      (∀ γ : DiscStringLink (f.trans p),
        π' (Clasper.StringLinkClass.mk γ) = HomotopyClass.mk γ) ∧
      ∀ G : HomotopyClass p →* HomotopyClass (f.trans p),
        (∀ a, π' (F a) = G (π a)) ↔ G = HomotopyClass.sublinkHom f := by
  obtain ⟨F, hF, -⟩ := exists_sublink_classHom (p := p) f
  obtain ⟨π, hπs, hπ⟩ := exists_homotopyClass_classHom (p := p)
  obtain ⟨π', hπs', hπ'⟩ := exists_homotopyClass_classHom (p := f.trans p)
  have h := sublinkHom_classHom f hF hπ hπ'
  refine ⟨F, π, π', hπs, hπs', fun γ => ⟨hπ γ, hF γ⟩, hπ', fun G => ⟨fun hG => ?_, ?_⟩⟩
  · exact MonoidHom.ext fun b => by
      obtain ⟨a, rfl⟩ := hπs b
      rw [← hG, h]
  · rintro rfl
    exact h

/-- Value. The strings that stay keep their curves and get the numbers that the injection
gives. -/
theorem sublinkHom_eq {m : ℕ} (f : Fin m ↪ Fin n) (γ : DiscStringLink p)
    (δ : DiscStringLink (f.trans p)) (h : ∀ i s, δ.curve i s = γ.curve (f i) s) :
    HomotopyClass.sublinkHom f (HomotopyClass.mk γ) = HomotopyClass.mk δ :=
  congrArg HomotopyClass.mk (Clasper.VerticalStringLink.ext (γ := γ.sublink f) (γ' := δ)
    (fun i s => Subtype.ext (congrArg Prod.fst (h i s)).symm)
    fun i s => (congrArg Prod.snd (h i s)).symm)

/-- Three points of the disc: those of the twist and `-3 / 4`. -/
def threePts : Fin 3 ↪ openDisc where
  toFun := ![twistPts 0, twistPts 1, discPt (-3 / 4) (by norm_num)]
  inj' := by
    intro i j h
    have h' := congrArg (fun z : openDisc => (z : ℂ).re) h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (norm_num [discPt, twistPts_zero, twistPts_one] at h')

/-- The twist beside a third straight string. -/
def twistBeside : DiscStringLink threePts :=
  ofHorizontal threePts ![twistStrings 0, twistStrings 1, fun _ => threePts 2]
    (fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_twistCurve
      · exact contDiff_const)
    (fun i t h => by
      fin_cases i
      · rfl
      · exact Subtype.ext (twistCurve_of_ends h)
      · rfl)
    (fun i j t h => by
      have h' := congrArg (fun z : openDisc => ‖(z : ℂ)‖) h
      have e := norm_twistCurve t
      have e2 : ‖(threePts 2 : ℂ)‖ = 3 / 4 := by
        show ‖(-3 / 4 : ℂ)‖ = 3 / 4
        norm_num
      fin_cases i <;> fin_cases j <;>
        first | rfl | (norm_num [discPt, twistStrings, e, e2] at h'))

/-- Non-example. Deleting the third string beside a twist keeps a non-trivial class, while
deleting all but one string leaves the trivial class. -/
theorem sublinkHom_twistBeside :
    HomotopyClass.sublinkHom (Fin.succAboveEmb 2) (HomotopyClass.mk twistBeside) ≠ 1 ∧
    ∀ f : Fin 1 ↪ Fin 3, HomotopyClass.sublinkHom f (HomotopyClass.mk twistBeside) = 1 := by
  refine ⟨fun h => ?_, fun f => (subsingleton_one _).elim _ _⟩
  refine not_linkHomotopic_twist_trivial ?_
  have e : LinkHomotopic (centres (Function.Embedding.trans (Fin.succAboveEmb 2) threePts))
      (twistBeside.sublink (Fin.succAboveEmb 2)).curve
      (trivial (Function.Embedding.trans (Fin.succAboveEmb 2) threePts)).curve :=
    HomotopyClass.mk_eq_mk_iff.1 h
  obtain ⟨H, hc, hm, he, hs, hd⟩ := e
  refine ⟨H, hc, hm, fun i t ht => ?_, fun i s hs' => ?_, hd⟩
  · fin_cases i <;> exact he _ t ht
  · fin_cases i <;> exact hs _ s hs'

/-- Property. For every string the deletion `δ_i` of it has a section which is a homomorphism, so
it maps the classes with one more string onto those with one fewer. -/
theorem exists_sublinkHom_section (p : Fin (n + 1) ↪ openDisc) (i : Fin (n + 1)) :
    (∃ s : HomotopyClass (i.succAboveEmb.trans p) →* HomotopyClass p,
      ∀ τ, HomotopyClass.sublinkHom i.succAboveEmb (s τ) = τ) ∧
    Function.Surjective (HomotopyClass.sublinkHom (p := p) i.succAboveEmb) := by
  obtain ⟨α, hα⟩ := LinkHomotopy.exists_isEscapeArc p i
  obtain ⟨s, -, hs⟩ := LinkHomotopy.exists_insertionHom hα
  exact ⟨⟨s, hs⟩, fun τ => ⟨s τ, hs τ⟩⟩

/-- Property. Erasing strands and then some of those left is erasing them at once, on the monoids
of isotopy classes. -/
theorem eraseHom_eraseHom {m l : ℕ} (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin m)
    (a : Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p)) :
    eraseHom g (eraseHom f a) = eraseHom (g.trans f) a := by
  obtain ⟨γ, rfl⟩ := Clasper.StringLinkClass.exists_mk_eq a
  rfl

/-- Value. Erasing the third strand beside a twist leaves a class other than the unit of `L_2`,
while erasing all but the first, straight, strand leaves the unit: erasing is neither constant
nor injective. -/
theorem eraseHom_twistBeside :
    eraseHom (Fin.succAboveEmb 2) (Clasper.StringLinkClass.mk twistBeside) ≠ 1 ∧
    eraseHom (Fin.castLEEmb (show 1 ≤ 3 by omega)) (Clasper.StringLinkClass.mk twistBeside) = 1 ∧
    Clasper.StringLinkClass.mk twistBeside ≠ 1 := by
  have h := sublinkHom_twistBeside.1
  refine ⟨fun e => h (congrArg toHomotopyClass e), ?_, fun e => h ?_⟩
  · refine congrArg Clasper.StringLinkClass.mk (Clasper.VerticalStringLink.ext (fun i t => ?_)
      fun i t => ?_)
    · fin_cases i
      rfl
    · fin_cases i
      rfl
  · exact (congrArg (fun a => toHomotopyClass (eraseHom (Fin.succAboveEmb 2) a)) e).trans
      (by simp only [map_one])


/-- Property. Erasing one strand, `L_{n+1} → L_n`, has a section: a homomorphism of monoids which
puts in a straight strand and is undone by the erasing. -/
theorem exists_eraseHom_section (p : Fin (n + 1) ↪ openDisc) (i : Fin (n + 1)) :
    ∃ σ : Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (i.succAboveEmb.trans p)) →*
        Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p),
      ∀ a, eraseHom i.succAboveEmb (σ a) = a ∧
        ∃ γ : DiscStringLink p, γ.IsStraight i ∧ Clasper.StringLinkClass.mk γ = σ a :=
  DiscStringLink.exists_eraseHom_section p i

/-- Property. Erasing one strand is onto. -/
theorem eraseHom_surjective (p : Fin (n + 1) ↪ openDisc) (i : Fin (n + 1)) :
    Function.Surjective (eraseHom (p := p) i.succAboveEmb) := by
  obtain ⟨σ, hσ⟩ := exists_eraseHom_section p i
  exact fun a => ⟨σ a, (hσ a).1⟩

/-- Value. The `k`-th strand of what is left has the curve of the strand `f k`. -/
theorem eraseHom_eq {m : ℕ} (f : Fin m ↪ Fin n) (γ : DiscStringLink p)
    (δ : DiscStringLink (f.trans p)) (h : ∀ k s, δ.curve k s = γ.curve (f k) s) :
    eraseHom f (Clasper.StringLinkClass.mk γ) = Clasper.StringLinkClass.mk δ :=
  congrArg Clasper.StringLinkClass.mk (Clasper.VerticalStringLink.ext (γ := γ.sublink f) (γ' := δ)
    (fun i s => Subtype.ext (congrArg Prod.fst (h i s)).symm)
    fun i s => (congrArg Prod.snd (h i s)).symm)

/-- Property. Erasing no strand changes nothing, and renumbering the strands loses nothing. -/
theorem eraseHom_perm :
    (∀ a : Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p),
      eraseHom (Function.Embedding.refl (Fin n)) a = a) ∧
    ∀ e : Equiv.Perm (Fin n), Function.Injective (eraseHom (p := p) e.toEmbedding) := by
  refine ⟨fun a => ?_, fun e a b h => ?_⟩
  · obtain ⟨γ, rfl⟩ := Clasper.StringLinkClass.exists_mk_eq a
    rfl
  · obtain ⟨γ, rfl⟩ := Clasper.StringLinkClass.exists_mk_eq a
    obtain ⟨δ, rfl⟩ := Clasper.StringLinkClass.exists_mk_eq b
    obtain ⟨Γ, ⟨⟨ε, hε, hc⟩, hs, hh⟩, h0, h1⟩ := (Clasper.StringLinkClass.mk_eq_mk_iff).1 h
    have back : ∀ t, ∃ δ' : DiscStringLink p,
        (∀ i u, δ'.strand (e i) u = (Γ t).strand i u) ∧
          ∀ i u, δ'.height (e i) u = (Γ t).height i u := fun t => by
      refine ⟨⟨(fun i => (Γ t).strand (e.symm i), fun i => (Γ t).height (e.symm i)),
        fun i => (Γ t).contMDiff_strand _, fun i => (Γ t).contDiff_height _, ?_,
        fun i => (Γ t).strand_mem_interior _, fun i _ => (Γ t).height_mem_Ioo _,
        fun i => (Γ t).velocity_ne_zero _, fun i j u v hu hv => ?_⟩, fun i u => ?_, fun i u => ?_⟩
      · refine ⟨ε, hε, fun i u hu => ?_⟩
        obtain ⟨h1, h2⟩ := hc t (e.symm i) u hu
        refine ⟨h1.trans ?_, h2⟩
        show p (e (e.symm i)) = p i
        rw [e.apply_symm_apply]
      · exact ((Γ t).eq_of_eq hu hv).imp (fun h => e.symm.injective h) id
      · show (Γ t).strand (e.symm (e i)) u = _
        rw [e.symm_apply_apply]
      · show (Γ t).height (e.symm (e i)) u = _
        rw [e.symm_apply_apply]
    choose Δ hΔs hΔh using back
    refine Clasper.StringLinkClass.mk_eq_mk ⟨Δ, ⟨⟨ε, hε, fun t i u hu => ?_⟩, fun i => ?_,
      fun i => ?_⟩, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := e.surjective i
      rw [hΔs, hΔh]
      exact hc t k u hu
    · obtain ⟨k, rfl⟩ := e.surjective i
      simpa only [hΔs] using hs k
    · obtain ⟨k, rfl⟩ := e.surjective i
      simpa only [hΔh] using hh k
    · refine Clasper.VerticalStringLink.ext (fun i u => ?_) fun i u => ?_ <;>
        obtain ⟨k, rfl⟩ := e.surjective i
      · rw [hΔs, h0]; rfl
      · rw [hΔh, h0]; rfl
    · refine Clasper.VerticalStringLink.ext (fun i u => ?_) fun i u => ?_ <;>
        obtain ⟨k, rfl⟩ := e.surjective i
      · rw [hΔs, h1]; rfl
      · rw [hΔh, h1]; rfl

/-- Value. Of the three ways to erase one strand beside a twist, those that erase a twisted
strand give the unit of `L_2`, and the one that erases the straight strand gives a class whose
powers are distinct. -/
theorem eraseHom_twistBeside_each :
    eraseHom (Fin.succAboveEmb 0) (Clasper.StringLinkClass.mk twistBeside) = 1 ∧
    eraseHom (Fin.succAboveEmb 1) (Clasper.StringLinkClass.mk twistBeside) = 1 ∧
    Function.Injective fun k : ℕ =>
      eraseHom (Fin.succAboveEmb 2) (Clasper.StringLinkClass.mk twistBeside) ^ k := by
  have key : ∀ (q : Fin 2 ↪ openDisc) (δ : DiscStringLink q), q = twistPts →
      (∀ i s, δ.curve i s = twist.curve i s) →
      Function.Injective fun k : ℕ => HomotopyClass.mk δ ^ k := by
    rintro q δ rfl h
    rw [show δ = twist from Clasper.VerticalStringLink.ext
      (fun i s => Subtype.ext (congrArg Prod.fst (h i s))) fun i s => congrArg Prod.snd (h i s)]
    exact mk_twist_pow_injective
  refine ⟨?_, ?_, fun k l h => ?_⟩
  · -- the twisting string runs in the disc of radius `1 / 2`, off the point `-3 / 4`
    let q : Fin 2 ↪ openDisc := (Fin.succAboveEmb (0 : Fin 3)).trans threePts
    let c : ℝ → ℝ → ℂ := fun s t =>
      (1 - Real.smoothTransition s) • twistCurve t + Real.smoothTransition s • (1 / 2 : ℂ)
    have hc : ∀ s t, ‖c s t‖ ≤ 1 / 2 := fun s t => mem_closedBall_zero_iff.1
      (convex_closedBall (0 : ℂ) (1 / 2) (mem_closedBall_zero_iff.2 (norm_twistCurve t).le)
        (mem_closedBall_zero_iff.2 (by norm_num))
        (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s) (by ring))
    have hd : ContDiff ℝ ∞ fun w : ℝ × ℝ => c w.1 w.2 :=
      ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
        (contDiff_twistCurve.comp contDiff_snd)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
    have hends : ∀ s t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → c s t = 1 / 2 := fun s t ht => by
      simp only [c, twistCurve_of_ends ht, ← add_smul, sub_add_cancel, one_smul]
    let Γ : ℝ → DiscStringLink q := fun s => ofHorizontal q
      ![fun t => discPt (c s t) ((hc s t).trans_lt (by norm_num)), fun _ => threePts 2]
      (fun i => by
        fin_cases i
        · exact hd.comp (contDiff_const.prodMk contDiff_id)
        · exact contDiff_const)
      (fun i t h => by
        fin_cases i
        · exact Subtype.ext (hends s t h)
        · rfl)
      (fun i j t h => by
        have e : ‖c s t‖ ≠ ‖(threePts 2 : ℂ)‖ := ((hc s t).trans_lt (by
          show (1 / 2 : ℝ) < ‖(-3 / 4 : ℂ)‖
          norm_num)).ne
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (congrArg (fun z : openDisc => ‖(z : ℂ)‖) h) e
        · exact absurd (congrArg (fun z : openDisc => ‖(z : ℂ)‖) h).symm e
        · rfl)
    refine Clasper.StringLinkClass.mk_eq_mk ⟨Γ, ⟨⟨1 / 4, by norm_num, fun s i t ht => ?_⟩,
      fun i => ?_, fun i => contDiff_snd⟩, ?_, ?_⟩
    · refine ⟨?_, rfl⟩
      fin_cases i
      · exact Subtype.ext (hends s t (ht.imp id fun h => by linarith))
      · rfl
    · fin_cases i
      · exact fun w => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
          (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞)
          (fun w : ℝ × ℝ => discPt (c w.1 w.2) ((hc w.1 w.2).trans_lt (by norm_num)))
          Set.univ w).1 (hd.contMDiff w)
      · exact contMDiff_const
    · refine Clasper.VerticalStringLink.ext (fun i t => ?_) fun _ _ => rfl
      fin_cases i
      · exact Subtype.ext (by simp [c, Γ, ofHorizontal, Clasper.VerticalStringLink.strand,
          twistBeside, discPt, twistStrings, DiscStringLink.sublink])
      · rfl
    · refine Clasper.VerticalStringLink.ext (fun i t => ?_) fun _ _ => rfl
      fin_cases i
      · exact Subtype.ext (by simp [c, Γ, ofHorizontal, Clasper.VerticalStringLink.strand,
          discPt, Clasper.VerticalStringLink.trivial, interiorPoints, q, threePts,
          twistPts])
      · rfl
  · refine congrArg Clasper.StringLinkClass.mk (Clasper.VerticalStringLink.ext (fun i t => ?_)
      fun i t => ?_) <;> fin_cases i <;> rfl
  · have h' := congrArg toHomotopyClass h
    simp only [map_pow] at h'
    refine key _ (twistBeside.sublink (Fin.succAboveEmb 2))
      (Function.Embedding.ext fun i => ?_) (fun i s => ?_) h'
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

/-- Value. The strands that stay may be numbered in either order: the twisted two, numbered
backwards, still give a class other than the unit of `L_2`. -/
theorem eraseHom_swap_twistBeside :
    eraseHom ((Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (Fin.succAboveEmb (2 : Fin 3)))
      (Clasper.StringLinkClass.mk twistBeside) ≠ 1 := fun h => by
  rw [← eraseHom_eraseHom] at h
  exact eraseHom_twistBeside.1 (eraseHom_perm.2 _ (h.trans (map_one _).symm))

/-- Four points of the disc: `0` and `1 / 2` are the second and the last, and the other two are
at distance `3 / 4` from `0`. -/
def fourPts : Fin 4 ↪ openDisc where
  toFun := ![discPt (-3 / 4) (by norm_num), twistPts 0, discPt (3 / 4) (by norm_num), twistPts 1]
  inj' := by
    intro i j h
    have h' := congrArg (fun z : openDisc => (z : ℂ).re) h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (norm_num [discPt, twistPts_zero, twistPts_one] at h')

/-- The last of four strands twists about the second; the first three are straight. -/
def twistLast : DiscStringLink fourPts :=
  ofHorizontal fourPts
    ![fun _ => discPt (-3 / 4) (by norm_num), twistStrings 0,
      fun _ => discPt (3 / 4) (by norm_num), twistStrings 1]
    (fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_twistCurve)
    (fun i t h => by
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact Subtype.ext (twistCurve_of_ends h))
    (fun i j t h => by
      have hn := congrArg (fun z : openDisc => ‖(z : ℂ)‖) h
      have hr := congrArg (fun z : openDisc => (z : ℂ).re) h
      have e := norm_twistCurve t
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (norm_num [discPt, twistStrings, twistPts_zero, e] at hn; done)
        | (norm_num [discPt, twistStrings, twistPts_zero] at hr))

/-- The injection that picks out the second and the last of four strands, in this order. -/
def secondLast : Fin 2 ↪ Fin 4 where
  toFun := ![1, 3]
  inj' := by decide

/-- A string link with the curves of the twist does not have the class one. -/
private theorem ne_one_of_eq_twist {q : Fin 2 ↪ openDisc} (δ : DiscStringLink q)
    (hq : q = twistPts) (h : ∀ i s, δ.curve i s = twist.curve i s) : HomotopyClass.mk δ ≠ 1 := by
  subst hq
  rw [show δ = twist from Clasper.VerticalStringLink.ext
    (fun i s => Subtype.ext (congrArg Prod.fst (h i s))) fun i s => congrArg Prod.snd (h i s)]
  exact twist_ne_one

/-- Value. Keeping the strands picked out by `f` keeps those very strands: the second and the last
of four form the twist, whose class is not the unit of `L_2`, while the first three, all straight,
form the unit of `L_3`. -/
theorem eraseHom_twistLast :
    eraseHom secondLast (Clasper.StringLinkClass.mk twistLast) ≠ 1 ∧
    eraseHom (Fin.succAboveEmb (3 : Fin 4)) (Clasper.StringLinkClass.mk twistLast) = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · refine ne_one_of_eq_twist (twistLast.sublink secondLast)
      (Function.Embedding.ext fun i => ?_) (fun i s => ?_)
      ((congrArg toHomotopyClass h).trans (map_one _))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  · refine congrArg Clasper.StringLinkClass.mk (Clasper.VerticalStringLink.ext (fun i t => ?_)
      fun i t => ?_) <;> fin_cases i <;> rfl

/-- Value. Keeping the second and the last of four strings keeps the twist up to link homotopy. -/
theorem sublinkHom_twistLast :
    HomotopyClass.sublinkHom secondLast (HomotopyClass.mk twistLast) ≠ 1 := by
  refine ne_one_of_eq_twist (twistLast.sublink secondLast)
    (Function.Embedding.ext fun i => ?_) (fun i s => ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

/-- Property. Up to link homotopy erasing is deletion on `H(n)`. -/
theorem toHomotopyClass_eraseHom {m : ℕ} (f : Fin m ↪ Fin n)
    (a : Clasper.StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p)) :
    toHomotopyClass (eraseHom f a) = HomotopyClass.sublinkHom f (toHomotopyClass a) := by
  obtain ⟨γ, rfl⟩ := Clasper.StringLinkClass.exists_mk_eq a
  rfl

end DiscStringLink.ClassSanity

end

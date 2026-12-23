/-
The monodromy homomorphism out of the braid group of the torus, closed or punctured.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Coordinates
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Topology.EllipticBraid.PuncturedTorus

/-!
# Homomorphisms out of the braid group of the torus

The points of a configuration are read after the quarter turn `(x, y) ↦ (y, -x)`, so that the base
points of `EllipticBraid.basepoint` lie on the diagonal. The products of elementary moves of short
motions then descend to a local cocycle on unordered configurations (`MoveRel.configCocycle`), and
its holonomy `MoveRel.braidHom` is a homomorphism out of `EllipticBraid.PuncturedTorusBraidGroup`,
whose value on a loop given by real coordinates is computed by `MoveRel.braidHom_loopOfFamily`. The
torus is punctured if `hole` holds and closed otherwise.
-/

open Filter Topology unitInterval

namespace PuncturedTorusBraid

variable {hole : Prop} {m : ℕ}

/-- Ordered configurations of `m + 1` points of the torus, punctured if `hole` holds. -/
abbrev Ordered (hole : Prop) (m : ℕ) : Type :=
  TopCat.configurationSpace (Fin (m + 1)) (EllipticBraid.PuncturedTorus hole)

/-- Unordered configurations of `m + 1` points of the torus, punctured if `hole` holds. -/
abbrev Unordered (hole : Prop) (m : ℕ) : Type :=
  UnorderedConfigurationSpace (Fin (m + 1)) (EllipticBraid.PuncturedTorus hole)

/-- The points of a configuration after the quarter turn `(x, y) ↦ (y, -x)`. -/
def turned (f : Ordered hole m) : Fin (m + 1) → UnitAddCircle × UnitAddCircle :=
  fun i => ((f.1 i).1.2, -(f.1 i).1.1)

/-- The turned points depend continuously on the configuration. -/
theorem continuous_turned : Continuous (turned : Ordered hole m → _) := by
  refine continuous_pi fun i => ?_
  have h : Continuous fun f : Ordered hole m => (f.1 i).1 :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_induced_dom)
  exact h.snd.prodMk h.fst.neg

/-- The turned points are distinct. -/
theorem turned_injective (f : Ordered hole m) : Function.Injective (turned f) := fun i j h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact f.2 (Subtype.ext (Prod.ext (neg_inj.1 h2) h1))

/-- The turned points avoid the puncture. -/
theorem turned_ne_zero (f : Ordered hole m) (hp : hole) (i : Fin (m + 1)) :
    turned f i ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact (f.1 i).2 hp (Prod.ext (neg_eq_zero.1 h2) h1)

/-- Renumbering of an ordered configuration. -/
def renumber (τ : Equiv.Perm (Fin (m + 1))) (f : Ordered hole m) : Ordered hole m :=
  ⟨f.1 ∘ τ, f.2.comp τ.injective⟩

/-- Renumbering commutes with turning. -/
theorem turned_renumber (τ : Equiv.Perm (Fin (m + 1))) (f : Ordered hole m) :
    turned (renumber τ f) = turned f ∘ τ :=
  rfl

/-- Renumbering is continuous. -/
theorem continuous_renumber (τ : Equiv.Perm (Fin (m + 1))) :
    Continuous (renumber τ : Ordered hole m → _) :=
  continuous_induced_rng.2
    (continuous_pi fun i => (continuous_apply (τ i)).comp continuous_induced_dom)

/-- Forgetting the numbering. -/
def forget (f : Ordered hole m) : Unordered hole m :=
  Quot.mk _ f

/-- Forgetting the numbering is continuous. -/
theorem continuous_forget : Continuous (forget : Ordered hole m → _) :=
  continuous_quot_mk

/-- Every unordered configuration can be numbered. -/
theorem forget_surjective : Function.Surjective (forget : Ordered hole m → _) :=
  Quot.mk_surjective

/-- Two numbered configurations have the same points iff they differ by a renumbering. -/
theorem forget_eq_iff {f g : Ordered hole m} : forget f = forget g ↔ ∃ τ, g = renumber τ f := by
  refine ⟨fun h => ?_, fun ⟨τ, hτ⟩ => Quot.sound ⟨τ, congrArg Subtype.val hτ⟩⟩
  have hrange : Set.range g.1 = Set.range f.1 := by
    have := congrArg (Quot.lift (fun f : Ordered hole m => Set.range f.1) (by
      rintro a b ⟨τ, hτ⟩
      show Set.range a.1 = Set.range b.1
      rw [hτ, Set.range_comp, τ.range_eq_univ, Set.image_univ])) h
    exact this.symm
  let e := (Equiv.ofInjective g.1 g.2).trans
    ((Equiv.setCongr hrange).trans (Equiv.ofInjective f.1 f.2).symm)
  refine ⟨e, Subtype.ext (funext fun i => ?_)⟩
  show g.1 i = f.1 (e i)
  simp [e, Equiv.apply_ofInjective_symm]

/-- Forgetting the numbering is an open map. -/
theorem isOpenMap_forget : IsOpenMap (forget : Ordered hole m → _) := fun U hU => by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  show IsOpen (forget ⁻¹' (forget '' U))
  have e : forget ⁻¹' (forget '' U) = ⋃ τ, renumber τ ⁻¹' U := by
    ext g
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨f, hf, hfg⟩
      obtain ⟨τ, hτ⟩ := forget_eq_iff.1 hfg.symm
      exact ⟨τ, hτ ▸ hf⟩
    · rintro ⟨τ, hτ⟩
      exact ⟨_, hτ, (forget_eq_iff.2 ⟨τ, rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun τ => (continuous_renumber τ).isOpen_preimage _ hU

/-- The numbered configurations form a Hausdorff space. -/
instance : T2Space (Ordered hole m) :=
  Topology.IsEmbedding.t2Space (f := fun f : Ordered hole m => f.1)
    ⟨⟨rfl⟩, Subtype.val_injective⟩

/-- Near a numbered configuration the numbering is determined by the points. -/
theorem exists_injOn_forget (f : Ordered hole m) :
    ∃ U ∈ 𝓝 f, Set.InjOn forget U := by
  have h : ∀ τ : Equiv.Perm (Fin (m + 1)), τ ≠ 1 → ∀ᶠ p in 𝓝 f ×ˢ 𝓝 f, renumber τ p.1 ≠ p.2 := by
    intro τ hτ
    have hne : renumber τ f ≠ f := fun e => hτ (Equiv.ext fun i => f.2 (congrFun
      (congrArg Subtype.val e) i))
    obtain ⟨A, B, hA, hB, hfA, hfB, hAB⟩ := t2_separation hne
    refine mem_of_superset (prod_mem_prod
      ((continuous_renumber τ).continuousAt.preimage_mem_nhds (hA.mem_nhds hfA))
      (hB.mem_nhds hfB)) fun p hp e => Set.disjoint_left.1 hAB hp.1 (e ▸ hp.2)
  have hall : ∀ᶠ p in 𝓝 f ×ˢ 𝓝 f, ∀ τ : Equiv.Perm (Fin (m + 1)), τ ≠ 1 →
      renumber τ p.1 ≠ p.2 :=
    eventually_all.2 fun τ => by
      by_cases hτ : τ = 1
      · exact Eventually.of_forall fun p h => absurd hτ h
      · exact (h τ hτ).mono fun p hp _ => hp
  obtain ⟨U, hU, hUU⟩ := (eventually_prod_self_iff
    (r := fun a b => ∀ τ : Equiv.Perm (Fin (m + 1)), τ ≠ 1 → renumber τ a ≠ b)).1 hall
  refine ⟨U, hU, fun a ha b hb e => ?_⟩
  obtain ⟨τ, rfl⟩ := forget_eq_iff.1 e
  by_cases hτ : τ = 1
  · subst hτ; exact Subtype.ext rfl
  · exact absurd rfl (hUU a ha _ hb τ hτ)

/-- A numbering of an unordered configuration. -/
noncomputable def numbering (S : Unordered hole m) : Ordered hole m :=
  (forget_surjective S).choose

/-- The chosen numbering has the given points. -/
theorem forget_numbering (S : Unordered hole m) : forget (numbering S) = S :=
  (forget_surjective S).choose_spec

/-- A neighbourhood of the chosen numbering on which the points determine the numbering. -/
noncomputable def chart (S : Unordered hole m) : Set (Ordered hole m) :=
  (exists_injOn_forget (numbering S)).choose

/-- The chart is a neighbourhood. -/
theorem chart_mem_nhds (S : Unordered hole m) : chart S ∈ 𝓝 (numbering S) :=
  (exists_injOn_forget (numbering S)).choose_spec.1

/-- The numbering is injective on the chart. -/
theorem injOn_chart (S : Unordered hole m) : Set.InjOn forget (chart S) :=
  (exists_injOn_forget (numbering S)).choose_spec.2

namespace MoveRel

variable {G : Type*} [Group G] {T : Fin m → G} {P : G} {H : Fin (m + 1) → G}
  (hM : MoveRel hole T P H)
include hM

open scoped Classical in
/-- The product of elementary moves of the short motion between unordered configurations. -/
noncomputable def configCocycle (S S' : Unordered hole m) : G :=
  if h : ∃ g ∈ chart S, forget g = S' then
    hM.tupleMotion (turned (numbering S)) (turned h.choose)
  else 1

/-- On numbered configurations near each other the cocycle is the product of moves. -/
theorem eventually_configCocycle (f : Ordered hole m) :
    ∀ᶠ g in 𝓝 f, hM.configCocycle (forget f) (forget g) =
      hM.tupleMotion (turned f) (turned g) := by
  classical
  obtain ⟨τ, hτ⟩ := forget_eq_iff.1 (forget_numbering (forget f)).symm
  have h1 : renumber τ ⁻¹' chart (forget f) ∈ 𝓝 f :=
    (continuous_renumber τ).continuousAt.preimage_mem_nhds (hτ ▸ chart_mem_nhds (forget f))
  have h2 := continuous_turned.continuousAt.eventually
    (hM.eventually_tupleMotion_comp (turned_injective f))
  filter_upwards [h1, h2] with g hg hg2
  have hex : ∃ g' ∈ chart (forget f), forget g' = forget g :=
    ⟨renumber τ g, hg, (forget_eq_iff.2 ⟨τ, rfl⟩).symm⟩
  have hc : hex.choose = renumber τ g :=
    injOn_chart (forget f) hex.choose_spec.1 hg
      (hex.choose_spec.2.trans (forget_eq_iff.2 ⟨τ, rfl⟩))
  rw [configCocycle, dif_pos hex, hc, hτ, turned_renumber, turned_renumber, hg2 τ]

/-- The short motions of unordered configurations form a local cocycle. -/
theorem isLocalCocycle_configCocycle : IsLocalCocycle hM.configCocycle where
  self S := by
    obtain ⟨f, rfl⟩ := forget_surjective S
    rw [(hM.eventually_configCocycle f).self_of_nhds,
      hM.tupleMotion_self (turned_injective f)]
  trans S := by
    obtain ⟨f, rfl⟩ := forget_surjective S
    refine eventually_map.mpr ?_ |>.filter_mono (isOpenMap_forget.nhds_le f)
    filter_upwards [hM.eventually_configCocycle f, (hM.eventually_configCocycle f).eventually_nhds,
      continuous_turned.continuousAt.eventually
        (hM.eventually_tupleMotion_mul (turned_injective f) (turned_ne_zero f))] with g h1 h2 h3
    refine eventually_map.mpr ?_ |>.filter_mono (isOpenMap_forget.nhds_le g)
    filter_upwards [h2, hM.eventually_configCocycle g,
      continuous_turned.continuousAt.eventually (h3 (turned_injective g))]
      with h k1 k2 k3
    rw [k1, h1, k2, k3]

/-- The homomorphism out of the braid group of the torus that the elementary moves define. -/
noncomputable def braidHom : EllipticBraid.PuncturedTorusBraidGroup hole (m + 1) →* G :=
  hM.isLocalCocycle_configCocycle.holonomy (EllipticBraid.basepoint hole (m + 1))

/-- The value on a loop given by real coordinates, from a function that follows the products of
moves along the turned coordinates `((f t i).2, -(f t i).1)`. -/
theorem braidHom_loopOfFamily (f : I → Fin (m + 1) → ℝ × ℝ) (hc : Continuous f)
    (hf : ∀ t, EllipticBraid.IsAdmissible (f t)) (τ : Equiv.Perm (Fin (m + 1)))
    (h₀ : f 0 = EllipticBraid.basePoints (m + 1))
    (h₁ : ∀ i, EllipticBraid.torusPoint (f 1 i) =
      EllipticBraid.torusPoint (EllipticBraid.basePoints (m + 1) (τ i)))
    (h : I → G)
    (hh : ∀ t, ∀ᶠ s in 𝓝 t, h s = h t *
      hM.motion (wrap fun i => ((f t i).2, -(f t i).1))
        (fun i => wrap (fun i => ((f t i).2, -(f t i).1)) i +
          (((f s i).2, -(f s i).1) - ((f t i).2, -(f t i).1)))) :
    hM.braidHom (EllipticBraid.loopOfFamily hole f hc hf τ h₀ h₁) = (h 1)⁻¹ * h 0 := by
  let Γ : I → Ordered hole m := fun t =>
    ⟨fun i => ⟨EllipticBraid.torusPoint (f t i), fun _ => (hf t).1 i⟩,
      fun _ _ e => (hf t).2 (congrArg Subtype.val e)⟩
  have hΓ : Continuous Γ := by
    refine continuous_induced_rng.2 (continuous_pi fun i => Continuous.subtype_mk ?_ _)
    exact ((AddCircle.continuous_mk' 1).comp
        (continuous_fst.comp ((continuous_apply i).comp hc))).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_snd.comp ((continuous_apply i).comp hc)))
  refine hM.isLocalCocycle_configCocycle.holonomy_eq _ h fun t => ?_
  have hsmall : ∀ᶠ s in 𝓝 t, ∀ i, |(f s i).1 - (f t i).1| < 1 / 2 ∧
      |(f s i).2 - (f t i).2| < 1 / 2 := by
    refine eventually_all.2 fun i => ?_
    have hi : Continuous fun s => f s i := (continuous_apply i).comp hc
    have a1 : Tendsto (fun s => |(f s i).1 - (f t i).1|) (𝓝 t) (𝓝 0) := by
      simpa using ((hi.fst.sub (continuous_const (y := (f t i).1))).abs).tendsto t
    have a2 : Tendsto (fun s => |(f s i).2 - (f t i).2|) (𝓝 t) (𝓝 0) := by
      simpa using ((hi.snd.sub (continuous_const (y := (f t i).2))).abs).tendsto t
    exact (a1.eventually_lt_const (by norm_num)).and (a2.eventually_lt_const (by norm_num))
  filter_upwards [hh t, hΓ.continuousAt.eventually (hM.eventually_configCocycle (Γ t)), hsmall]
    with s hs hs' hss
  rw [hs]
  congr 1
  refine Eq.trans ?_ hs'.symm
  have hcoord : coord (turned (Γ t)) = wrap fun i => ((f t i).2, -(f t i).1) := by
    funext i
    simp only [coord, turned, wrap, Γ, EllipticBraid.torusPoint, ← AddCircle.coe_neg, lift₀_coe]
  rw [tupleMotion, nearCoord, hcoord]
  congr 1
  funext i
  have hi := hss i
  rw [abs_lt, abs_lt] at hi
  simp only [Pi.add_apply, dispVec, turned, Γ, EllipticBraid.torusPoint, ← AddCircle.coe_neg,
    ← AddCircle.coe_sub]
  rw [disp₀_coe (by linarith) (by linarith), disp₀_coe (by linarith) (by linarith)]
  rfl

end MoveRel

end PuncturedTorusBraid

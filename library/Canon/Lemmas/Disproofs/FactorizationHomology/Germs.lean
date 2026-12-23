import Canon.Lemmas.Disproofs.FactorizationHomology.AtInfinity

/-!
# Homotopy classes of pointed germs

A pointed germ between pointed spaces is a map that is continuous near the base point and keeps
the base points.  Two pointed germs are homotopic when a homotopy between them that keeps the base
points is continuous near the base point of the source.  Homotopy is an equivalence relation that
is compatible with composition, so that the homotopy classes of pointed germs to a fixed pointed
space are a contravariant homotopy invariant of the local shape of a pointed space.

## Main definitions and results

* `Disproofs.PointedGerm p q`: pointed germs.
* `Disproofs.PointedGerm.Homotopic`: homotopy of pointed germs.
* `Disproofs.GermClass p q`: the homotopy classes, and `Disproofs.GermClass.pull`,
  composition with a pointed germ.
* `Disproofs.contractibleAtInfinity_iff`: a space is contractible at infinity when the germ
  at infinity of the identity of its one-point compactification is homotopic to a constant germ.
-/

open Set Topology OnePoint unitInterval

namespace Disproofs

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {p : X} {q : Y} {r : Z}

/-- A *pointed germ* from the space `X` with base point `p` to the space `Y` with base point `q`:
a map that sends `p` to `q` and is continuous on a neighbourhood of `p`. -/
structure PointedGerm (p : X) (q : Y) where
  /-- The map. -/
  toFun : X → Y
  /-- It keeps the base points. -/
  map_base : toFun p = q
  /-- It is continuous near the base point. -/
  exists_continuousOn : ∃ U ∈ 𝓝 p, ContinuousOn toFun U

namespace PointedGerm

instance : CoeFun (PointedGerm p q) fun _ => X → Y :=
  ⟨toFun⟩

/-- A pointed germ is continuous at the base point. -/
theorem continuousAt (f : PointedGerm p q) : ContinuousAt f p := by
  obtain ⟨U, hU, hf⟩ := f.exists_continuousOn
  exact hf.continuousAt hU

/-- The pointed germ of a continuous map. -/
@[simps]
def ofContinuousMap (f : C(X, Y)) (hf : f p = q) : PointedGerm p q :=
  ⟨f, hf, univ, Filter.univ_mem, f.continuous.continuousOn⟩

/-- The constant pointed germ. -/
@[simps]
def const (p : X) (q : Y) : PointedGerm p q :=
  ⟨fun _ => q, rfl, univ, Filter.univ_mem, continuousOn_const⟩

/-- The composite of two pointed germs. -/
@[simps]
def comp (g : PointedGerm q r) (f : PointedGerm p q) : PointedGerm p r where
  toFun := g ∘ f
  map_base := by rw [Function.comp_apply, f.map_base, g.map_base]
  exists_continuousOn := by
    obtain ⟨U, hU, hf⟩ := f.exists_continuousOn
    obtain ⟨V, hV, hg⟩ := g.exists_continuousOn
    exact ⟨U ∩ f ⁻¹' V, Filter.inter_mem hU (f.continuousAt (f.map_base.symm ▸ hV)),
      hg.comp (hf.mono inter_subset_left) fun x hx => hx.2⟩

/-- Two pointed germs are *homotopic* when there is a homotopy between them that keeps the base
points and is continuous on a neighbourhood of the base point of the source. -/
def Homotopic (f g : PointedGerm p q) : Prop :=
  ∃ U ∈ 𝓝 p, ∃ H : X × I → Y, ContinuousOn H (U ×ˢ univ) ∧ (∀ x ∈ U, H (x, 0) = f x) ∧
    (∀ x ∈ U, H (x, 1) = g x) ∧ ∀ t, H (p, t) = q

namespace Homotopic

variable {f g h : PointedGerm p q}

/-- Pointed germs with the same values near the base point are homotopic. -/
theorem of_eqOn {U : Set X} (hU : U ∈ 𝓝 p) (h : EqOn f g U) : f.Homotopic g := by
  obtain ⟨V, hV, hf⟩ := f.exists_continuousOn
  exact ⟨U ∩ V, Filter.inter_mem hU hV, fun x => f x.1,
    hf.comp continuousOn_fst fun x hx => hx.1.2, fun _ _ => rfl, fun x hx => h hx.1,
    fun _ => f.map_base⟩

/-- Homotopy of pointed germs is reflexive. -/
theorem refl (f : PointedGerm p q) : f.Homotopic f :=
  of_eqOn Filter.univ_mem fun _ _ => rfl

/-- Homotopy of pointed germs is symmetric. -/
theorem symm (hfg : f.Homotopic g) : g.Homotopic f := by
  obtain ⟨U, hU, H, hH, h0, h1, hp⟩ := hfg
  exact ⟨U, hU, fun x => H (x.1, σ x.2), hH.comp (by fun_prop) fun x hx => ⟨hx.1, mem_univ _⟩,
    fun x hx => by simp [h1 x hx], fun x hx => by simp [h0 x hx], fun t => hp _⟩

/-- Homotopy of pointed germs is transitive. -/
theorem trans (hfg : f.Homotopic g) (hgh : g.Homotopic h) : f.Homotopic h := by
  obtain ⟨U, hU, H, hH, H0, H1, Hp⟩ := hfg
  obtain ⟨V, hV, K, hK, K0, K1, Kp⟩ := hgh
  let a : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let b : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  have hab : ∀ t : I, (t : ℝ) = 1 / 2 → a t = 1 ∧ b t = 0 := fun t ht => by
    simp only [a, b, ht]
    norm_num
  refine ⟨U ∩ V, Filter.inter_mem hU hV,
    fun x => if (x.2 : ℝ) ≤ 1 / 2 then H (x.1, a x.2) else K (x.1, b x.2), ?_, fun x hx => ?_,
    fun x hx => ?_, fun t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.if_le (f := fun x : ((U ∩ V) ×ˢ (univ : Set I) : Set (X × I)) =>
        (x.1.2 : ℝ)) (g := fun _ => 1 / 2)
      (hH.comp_continuous (by fun_prop) fun x => ⟨x.2.1.1, mem_univ _⟩)
      (hK.comp_continuous (by fun_prop) fun x => ⟨x.2.1.2, mem_univ _⟩)
      (by fun_prop) continuous_const fun x hx => ?_
    rw [(hab _ hx).1, (hab _ hx).2, H1 _ x.2.1.1, K0 _ x.2.1.2]
  · have h0 : a 0 = 0 := by simp [a]
    simp [h0, H0 x hx.1]
  · have h1 : b 1 = 1 := by
      simp only [b, Icc.coe_one]
      norm_num
    have h2 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [Icc.coe_one, if_neg h2, h1, K1 x hx.2]
  · dsimp only
    split_ifs
    · exact Hp _
    · exact Kp _

/-- Homotopic pointed germs stay homotopic after composition with a pointed germ on the right. -/
theorem comp_right {g g' : PointedGerm q r} (h : g.Homotopic g') (f : PointedGerm p q) :
    (g.comp f).Homotopic (g'.comp f) := by
  obtain ⟨V, hV, H, hH, H0, H1, Hq⟩ := h
  obtain ⟨U, hU, hf⟩ := f.exists_continuousOn
  refine ⟨U ∩ f ⁻¹' V, Filter.inter_mem hU (f.continuousAt (f.map_base.symm ▸ hV)),
    fun x => H (f x.1, x.2), hH.comp ?_ fun x hx => ⟨hx.1.2, mem_univ _⟩, fun x hx => H0 _ hx.2,
    fun x hx => H1 _ hx.2, fun t => by simp only [f.map_base, Hq]⟩
  exact (hf.comp continuousOn_fst fun x hx => hx.1.1).prodMk continuousOn_snd

/-- Homotopic pointed germs stay homotopic after composition with a pointed germ on the left. -/
theorem comp_left (g : PointedGerm q r) {f f' : PointedGerm p q} (h : f.Homotopic f') :
    (g.comp f).Homotopic (g.comp f') := by
  obtain ⟨U, hU, H, hH, H0, H1, Hp⟩ := h
  obtain ⟨V, hV, hg⟩ := g.exists_continuousOn
  obtain ⟨W, hW, hWU, hWV⟩ := exists_mem_nhds_forall_mem hU hH Hp hV
  exact ⟨W, hW, g ∘ H, hg.comp (hH.mono (prod_mono hWU subset_rfl)) fun x hx => hWV _ hx.1 _,
    fun x hx => congrArg g (H0 x (hWU hx)), fun x hx => congrArg g (H1 x (hWU hx)),
    fun t => by rw [Function.comp_apply, Hp, g.map_base]⟩

end Homotopic

/-- Homotopy of pointed germs, as an equivalence relation. -/
def setoid (p : X) (q : Y) : Setoid (PointedGerm p q) :=
  ⟨Homotopic, .refl, .symm, .trans⟩

end PointedGerm

/-- The homotopy classes of pointed germs. -/
def GermClass (p : X) (q : Y) : Type _ :=
  Quotient (PointedGerm.setoid p q)

namespace GermClass

/-- The homotopy class of a pointed germ. -/
def mk (f : PointedGerm p q) : GermClass p q :=
  Quotient.mk _ f

/-- Two pointed germs have the same class when they are homotopic. -/
theorem mk_eq_mk {f g : PointedGerm p q} : mk f = mk g ↔ f.Homotopic g :=
  Quotient.eq

/-- Every class is the class of a pointed germ. -/
theorem exists_mk (x : GermClass p q) : ∃ f : PointedGerm p q, mk f = x :=
  Quotient.exists_rep x

/-- Composition of homotopy classes of pointed germs with a pointed germ. -/
def pull (f : PointedGerm p q) : GermClass q r → GermClass p r :=
  Quotient.map (fun g => g.comp f) fun _ _ h => PointedGerm.Homotopic.comp_right h f

@[simp]
theorem pull_mk (f : PointedGerm p q) (g : PointedGerm q r) : pull f (mk g) = mk (g.comp f) :=
  rfl

/-- Homotopic pointed germs give the same map of homotopy classes. -/
theorem pull_eq_of_homotopic {f f' : PointedGerm p q} (h : f.Homotopic f') :
    pull (r := r) f = pull f' := by
  ext x
  obtain ⟨g, rfl⟩ := x.exists_mk
  exact mk_eq_mk.2 (PointedGerm.Homotopic.comp_left g h)

end GermClass

/-- A space is contractible at infinity when the germ at infinity of the identity of its one-point
compactification is homotopic to the constant germ. -/
theorem contractibleAtInfinity_iff {M : Type*} [TopologicalSpace M] :
    ContractibleAtInfinity M ↔ (PointedGerm.ofContinuousMap (.id (OnePoint M)) rfl).Homotopic
      (PointedGerm.const (∞ : OnePoint M) ∞) :=
  Iff.rfl

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

import Canon.Geometry.Manifold.FlatConnection.ModuliStack
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Tests for the moduli stack of flat connections

With one base point in each path component the moduli stack is equivalent to the groupoid of
homomorphisms of the fundamental groups under conjugation; on the circle it is the adjoint
quotient, by the holonomy around the circle, continuously. Flat connections vary continuously and
are separated by their parallel transports.
-/

noncomputable section ModuliStackTests

namespace FlatConnectionModuliStackSanity

open CategoryTheory FlatConnection

attribute [local instance] conjugationTopology conjugationArrowTopology connectionTopology
  gaugeTopology

/-- Flat connections by holonomy, as a groupoid. -/
abbrev HolonomyGroupoid (M : Type*) [TopologicalSpace M] (G : Type*) [Group G] : Type _ :=
  Core (FundamentalGroupoid M ⥤ SingleObj G)

/-- A base point in each path component. -/
def IsBasepointSet {X : Type*} [TopologicalSpace X] {κ : Type*} (p : κ → X) : Prop :=
  Function.Bijective fun i => ZerothHomotopy.mk (p i)

/-- Homomorphisms of the fundamental groups at the base points. -/
abbrev RepVariety (M : Type*) [TopologicalSpace M] {ι : Type*} (m : ι → M) (G : Type*)
    [Group G] : Type _ :=
  ∀ i, FundamentalGroup M (m i) →* G

/-- Conjugation at the base points. -/
local instance repVarietyAction {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M} {G : Type*}
    [Group G] : MulAction (ι → ConjAct G) (RepVariety M m G) where
  smul g ρ i := (MulAut.conj (ConjAct.ofConjAct (g i))).toMonoidHom.comp (ρ i)
  one_smul ρ := funext fun i => MonoidHom.ext fun x => by
    change MulAut.conj (ConjAct.ofConjAct ((1 : ι → ConjAct G) i)) (ρ i x) = ρ i x
    simp
  mul_smul g h ρ := funext fun i => MonoidHom.ext fun x => by
    change MulAut.conj (ConjAct.ofConjAct ((g * h) i)) (ρ i x) =
      MulAut.conj (ConjAct.ofConjAct (g i)) (MulAut.conj (ConjAct.ofConjAct (h i)) (ρ i x))
    simp [mul_assoc]

/-- The groupoid of the homomorphisms under conjugation. -/
abbrev BasedHolonomyGroupoid (M : Type*) [TopologicalSpace M] {ι : Type*} (m : ι → M)
    (G : Type*) [Group G] (_hm : IsBasepointSet m) : Type _ :=
  ActionCategory (ι → ConjAct G) (RepVariety M m G)

/-- The loop `t ↦ exp (2 π i t)`. -/
def circleGenerator : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t)
  continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp [Circle.exp_two_pi]

/-- The holonomy around the circle. -/
def circleHolonomy (G : Type*) [Group G] :
    RepVariety Circle (fun _ : Unit => 1) G →ₑ[Pi.evalMonoidHom (fun _ => ConjAct G) ()] G where
  toFun ρ := ρ () (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGenerator))
  map_smul' _ _ := rfl

/-- One point on the circle is a set of base points, one for each component. -/
theorem isBasepointSet_circle : IsBasepointSet (fun _ : Unit => (1 : Circle)) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun c => ⟨(), ?_⟩⟩
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  exact ZerothHomotopy.sound (PathConnectedSpace.joined (1 : Circle) x).some

/-- The holonomy of `F` at the base point `mᵢ`: `F` on the loops at `mᵢ`. -/
def basedHolonomy {M : Type*} [TopologicalSpace M] {G : Type*} [Group G] {ι : Type*}
    (F : FundamentalGroupoid M ⥤ SingleObj G) (m : ι → M) (i : ι) :
    FundamentalGroup M (m i) →* G where
  toFun γ := F.map γ
  map_one' := F.map_id _
  map_mul' a b := F.map_comp b a

/-- A morphism of the fundamental groupoid joins its ends. -/
theorem zerothHomotopy_eq_of_hom {M : Type*} [TopologicalSpace M] {x y : M}
    (γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    ZerothHomotopy.mk x = ZerothHomotopy.mk y := by
  induction γ using Quotient.inductionOn with
  | h p => exact ZerothHomotopy.sound p

/-- The index of the base point of the path component of `x`. -/
noncomputable def basepointIndex {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    (hm : IsBasepointSet m) (x : M) : ι :=
  Function.surjInv hm.2 (ZerothHomotopy.mk x)

/-- A chosen path from the base point of the path component of `x` to `x`. -/
noncomputable def basepointPath {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    (hm : IsBasepointSet m) (x : M) :
    FundamentalGroupoid.mk (m (basepointIndex hm x)) ⟶ FundamentalGroupoid.mk x :=
  ⟦(Quotient.exact (Function.surjInv_eq hm.2 (ZerothHomotopy.mk x)) : Joined _ _).somePath⟧

/-- A base point joined to `x` is the base point of the component of `x`. -/
theorem basepointIndex_eq {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    (hm : IsBasepointSet m) {i : ι} {x : M}
    (q : FundamentalGroupoid.mk (m i) ⟶ FundamentalGroupoid.mk x) : basepointIndex hm x = i :=
  hm.1 ((zerothHomotopy_eq_of_hom (basepointPath hm x)).trans (zerothHomotopy_eq_of_hom q).symm)

/-- The two ends of a morphism have the same base point. -/
theorem basepointIndex_eq_of_hom {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    (hm : IsBasepointSet m) {x y : M}
    (γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    basepointIndex hm y = basepointIndex hm x :=
  basepointIndex_eq hm (basepointPath hm x ≫ γ)

/-- If `g` conjugates the holonomies of `F` into those of `F'` at every base point, then
`F'(q) gᵢ F(q)⁻¹` does not depend on the path `q` from a base point to `x`. -/
theorem conj_basepointPath_eq {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    {G : Type*} [Group G] (hm : IsBasepointSet m) (F F' : FundamentalGroupoid M ⥤ SingleObj G)
    (g : ι → G) (hg : ∀ i (γ : FundamentalGroupoid.mk (m i) ⟶ FundamentalGroupoid.mk (m i)),
      g i * F.map γ * (g i)⁻¹ = F'.map γ)
    {x : M} (i j : ι) (q : FundamentalGroupoid.mk (m i) ⟶ FundamentalGroupoid.mk x)
    (q' : FundamentalGroupoid.mk (m j) ⟶ FundamentalGroupoid.mk x) :
    F'.map q * g i * (F.map q)⁻¹ = F'.map q' * g j * (F.map q')⁻¹ := by
  obtain rfl : i = j := hm.1 ((zerothHomotopy_eq_of_hom q).trans (zerothHomotopy_eq_of_hom q').symm)
  have h := hg i (q ≫ inv q')
  rw [F.map_comp, F'.map_comp, F.map_inv, F'.map_inv, SingleObj.inv_as_inv,
    SingleObj.inv_as_inv] at h
  change g i * ((F.map q')⁻¹ * F.map q) * (g i)⁻¹ = (F'.map q')⁻¹ * F'.map q at h
  rw [show F'.map q = F'.map q' * (g i * ((F.map q')⁻¹ * F.map q) * (g i)⁻¹) by
    rw [h]; group]
  group

/-- Evaluation at the base points, `M_M → ∏ᵢ Hom(π₁(M, mᵢ), G) // G^ι`. -/
noncomputable def evalAtBasepoints {M : Type*} [TopologicalSpace M] {ι : Type*} (m : ι → M)
    (G : Type*) [Group G] (hm : IsBasepointSet m) :
    HolonomyGroupoid M G ⥤ BasedHolonomyGroupoid M m G hm where
  obj F := ActionCategory.objEquiv _ _ (fun i => basedHolonomy F.of m i)
  map {F F'} η := ⟨fun i => ConjAct.toConjAct (η.iso.hom.app (FundamentalGroupoid.mk (m i)) : G),
    funext fun i => MonoidHom.ext fun γ => by
      have h : (η.iso.hom.app (FundamentalGroupoid.mk (m i)) : G) * F.of.map γ =
          F'.of.map γ * η.iso.hom.app (FundamentalGroupoid.mk (m i)) :=
        η.iso.hom.naturality γ
      show MulAut.conj (η.iso.hom.app (FundamentalGroupoid.mk (m i)) : G) (F.of.map γ) =
        F'.of.map γ
      rw [MulAut.conj_apply, h]
      group⟩
  map_id F := rfl
  map_comp η θ := rfl

/-- Evaluation at the base points is faithful. -/
theorem evalAtBasepoints_faithful {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    {G : Type*} [Group G] (hm : IsBasepointSet m) : (evalAtBasepoints m G hm).Faithful where
  map_injective {F F'} η θ h := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext x
    have hi := congrFun (congrArg Subtype.val h) (basepointIndex hm x.as)
    have hi' : (η.iso.hom.app (FundamentalGroupoid.mk (m (basepointIndex hm x.as))) : G) =
        θ.iso.hom.app (FundamentalGroupoid.mk (m (basepointIndex hm x.as))) :=
      ConjAct.toConjAct.injective hi
    have h1 : (η.iso.hom.app x : G) * F.of.map (basepointPath hm x.as) =
        F'.of.map (basepointPath hm x.as) *
          η.iso.hom.app (FundamentalGroupoid.mk (m (basepointIndex hm x.as))) :=
      η.iso.hom.naturality (basepointPath hm x.as)
    have h2 : (θ.iso.hom.app x : G) * F.of.map (basepointPath hm x.as) =
        F'.of.map (basepointPath hm x.as) *
          θ.iso.hom.app (FundamentalGroupoid.mk (m (basepointIndex hm x.as))) :=
      θ.iso.hom.naturality (basepointPath hm x.as)
    exact mul_right_cancel (h1.trans (hi' ▸ h2.symm))

/-- Evaluation at the base points is full. -/
theorem evalAtBasepoints_full {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    {G : Type*} [Group G] (hm : IsBasepointSet m) : (evalAtBasepoints m G hm).Full where
  map_surjective {F F'} f := by
    let g : ι → G := fun i => ConjAct.ofConjAct (f.val i)
    have hg : ∀ i (γ : FundamentalGroupoid.mk (m i) ⟶ FundamentalGroupoid.mk (m i)),
        g i * F.of.map γ * (g i)⁻¹ = F'.of.map γ := fun i γ => by
      have := DFunLike.congr_fun (congrFun f.property i) γ
      exact (MulAut.conj_apply _ _).symm.trans this
    let e : ∀ x : FundamentalGroupoid M, (F.of.obj x ⟶ F'.of.obj x) := fun x =>
      (F'.of.map (basepointPath hm x.as) * g (basepointIndex hm x.as) *
        (F.of.map (basepointPath hm x.as))⁻¹ : G)
    have nat : ∀ {x y : FundamentalGroupoid M} (γ : x ⟶ y),
        F.of.map γ ≫ e y = e x ≫ F'.of.map γ := fun {x y} γ => by
      change e y * F.of.map γ = F'.of.map γ * e x
      have k := conj_basepointPath_eq hm F.of F'.of g hg (basepointIndex hm x.as)
        (basepointIndex hm y.as) (basepointPath hm x.as ≫ γ) (basepointPath hm y.as)
      rw [F.of.map_comp, F'.of.map_comp] at k
      change F'.of.map γ * F'.of.map (basepointPath hm x.as) * g (basepointIndex hm x.as) *
        (F.of.map γ * F.of.map (basepointPath hm x.as))⁻¹ = e y at k
      rw [← k]
      change _ = F'.of.map γ * (F'.of.map (basepointPath hm x.as) * g (basepointIndex hm x.as) *
        (F.of.map (basepointPath hm x.as))⁻¹)
      group
    let η : F.of ⟶ F'.of := { app := e, naturality := fun _ _ γ => nat γ }
    have : IsIso η := NatIso.isIso_of_isIso_app η
    refine ⟨⟨asIso η⟩, Subtype.ext (funext fun i => ?_)⟩
    change ConjAct.toConjAct (e (FundamentalGroupoid.mk (m i))) = f.val i
    have k := conj_basepointPath_eq hm F.of F'.of g hg (basepointIndex hm (m i)) i
      (basepointPath hm (m i)) (𝟙 _)
    rw [F.of.map_id, F'.of.map_id] at k
    change e (FundamentalGroupoid.mk (m i)) = 1 * g i * (1 : G)⁻¹ at k
    rw [k, one_mul, inv_one, mul_one]
    rfl

/-- A representation at `mᵢ` read at `mⱼ`, for `i = j`. -/
theorem repVariety_transport {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    {G : Type*} [Group G] (r : RepVariety M m G) {i j : ι} (h : i = j)
    (ℓ : FundamentalGroupoid.mk (m i) ⟶ FundamentalGroupoid.mk (m i)) :
    r i ℓ = r j (eqToHom (by rw [h]) ≫ ℓ ≫ eqToHom (by rw [h])) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The flat connection with holonomies `r` at the base points, transported along the chosen
paths `basepointPath`. -/
noncomputable def ofRepresentation {M : Type*} [TopologicalSpace M] {ι : Type*} (m : ι → M)
    {G : Type*} [Group G] (hm : IsBasepointSet m) (r : RepVariety M m G) :
    FundamentalGroupoid M ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {x y} γ := r (basepointIndex hm x.as) (basepointPath hm x.as ≫ γ ≫
    inv (basepointPath hm y.as) ≫ eqToHom (by rw [basepointIndex_eq_of_hom hm γ]))
  map_id x := by
    simp only [Category.id_comp, IsIso.hom_inv_id_assoc, eqToHom_refl]
    exact map_one _
  map_comp {x y z} γ δ := by
    change _ = r (basepointIndex hm y.as) _ * r (basepointIndex hm x.as) _
    rw [repVariety_transport r (basepointIndex_eq_of_hom hm γ)
      (basepointPath hm y.as ≫ δ ≫ inv (basepointPath hm z.as) ≫ _), ← map_mul]
    congr 1
    change _ = (basepointPath hm x.as ≫ γ ≫ inv (basepointPath hm y.as) ≫ eqToHom _) ≫
      eqToHom _ ≫ _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      IsIso.inv_hom_id_assoc, eqToHom_trans]

/-- The holonomies of `ofRepresentation m hm r` are those of `r`, conjugated at each base
point. -/
theorem basedHolonomy_ofRepresentation {M : Type*} [TopologicalSpace M] {ι : Type*}
    {m : ι → M} {G : Type*} [Group G] (hm : IsBasepointSet m) (r : RepVariety M m G) (i : ι)
    (γ : FundamentalGroupoid.mk (m i) ⟶ FundamentalGroupoid.mk (m i)) :
    basedHolonomy (ofRepresentation m hm r) m i γ =
      (r i (eqToHom (by rw [basepointIndex_eq hm (𝟙 (FundamentalGroupoid.mk (m i)))]) ≫
          basepointPath hm (m i)))⁻¹ * r i γ *
        r i (eqToHom (by rw [basepointIndex_eq hm (𝟙 (FundamentalGroupoid.mk (m i)))]) ≫
          basepointPath hm (m i)) := by
  change r (basepointIndex hm (m i))
    (basepointPath hm (m i) ≫ γ ≫ inv (basepointPath hm (m i)) ≫ eqToHom _) = _
  rw [eqToHom_refl, Category.comp_id,
    repVariety_transport r (basepointIndex_eq hm (𝟙 (FundamentalGroupoid.mk (m i)))),
    ← map_inv, ← map_mul, ← map_mul]
  congr 1
  change _ = (eqToHom _ ≫ basepointPath hm (m i)) ≫ γ ≫
    Groupoid.inv (eqToHom _ ≫ basepointPath hm (m i))
  rw [Groupoid.inv_eq_inv, IsIso.inv_comp, inv_eqToHom]
  simp only [Category.assoc]

/-- Evaluation at the base points is essentially surjective. -/
theorem evalAtBasepoints_essSurj {M : Type*} [TopologicalSpace M] {ι : Type*} {m : ι → M}
    {G : Type*} [Group G] (hm : IsBasepointSet m) : (evalAtBasepoints m G hm).EssSurj where
  mem_essImage ρ := by
    let r := ActionCategory.back ρ
    let Q : ∀ i, FundamentalGroupoid.mk (m i) ⟶ FundamentalGroupoid.mk (m i) := fun i =>
      eqToHom (by rw [basepointIndex_eq hm (𝟙 (FundamentalGroupoid.mk (m i)))]) ≫
        basepointPath hm (m i)
    let f : (evalAtBasepoints m G hm).obj ⟨ofRepresentation m hm r⟩ ⟶ ρ :=
      ⟨fun i => ConjAct.toConjAct (r i (Q i)), funext fun i => MonoidHom.ext fun γ => by
        show MulAut.conj (r i (Q i)) (basedHolonomy (ofRepresentation m hm r) m i γ) = r i γ
        rw [MulAut.conj_apply, basedHolonomy_ofRepresentation]
        exact (by intro a b; group : ∀ a b : G, a * (a⁻¹ * b * a) * a⁻¹ = b) _ _⟩
    exact ⟨⟨ofRepresentation m hm r⟩, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩

/-- For a set of base points `m`, one for each path component of `M`, the moduli stack `M_M` is
equivalent to its based presentation `∏ᵢ Hom(π₁(M, mᵢ), G) // G^ι`. -/
theorem moduli_equiv_basedModuliStack (M : Type*) [TopologicalSpace M] {ι : Type*} (m : ι → M)
    (G : Type*) [Group G] (hm : IsBasepointSet m) :
    Nonempty (HolonomyGroupoid M G ≌ BasedHolonomyGroupoid M m G hm) := by
  have : (evalAtBasepoints m G hm).IsEquivalence :=
    { faithful := evalAtBasepoints_faithful hm, full := evalAtBasepoints_full hm,
      essSurj := evalAtBasepoints_essSurj hm }
  exact ⟨(evalAtBasepoints m G hm).asEquivalence⟩

/-- The class of `circleGenerator` is the positive generator of `π₁(S¹, 1) ≅ ℤ`: the loop runs once
around the circle, counterclockwise. -/
theorem fundamentalGroupEquiv_circleLoop :
    Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGenerator)) =
      Multiplicative.ofAdd 1 := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff circleGenerator
    ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => rfl) 1).2 ?_
  simp

/-- The class of `circleGenerator` generates the fundamental group of the circle. -/
theorem zpowers_circleLoop :
    Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGenerator)) = ⊤ := by
  rw [eq_top_iff]
  intro α _
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 α), ?_⟩
  apply (Circle.fundamentalGroupEquiv 1).injective
  rw [map_zpow, fundamentalGroupEquiv_circleLoop, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- `circleGenerator` is not homotopic to the constant loop. -/
theorem not_homotopic_circleLoop_refl : ¬ Path.Homotopic circleGenerator (Path.refl 1) := by
  intro h
  have h1 := fundamentalGroupEquiv_circleLoop
  have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGenerator) = 1 :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)
  rw [h2, map_one] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- On points, the isomorphism `M_{S¹} ≅ G//G`: taking the holonomy around `circleGenerator` is a
bijection from the homomorphisms `π₁(S¹, 1) → G` onto `G`, for every group `G`. -/
theorem bijective_circleHolonomy (G : Type*) [Group G] :
    Function.Bijective (circleHolonomy G) := by
  constructor
  · intro ρ ρ' h
    funext u
    cases u
    refine MonoidHom.eq_of_eqOn_dense
      (s := {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGenerator)}) ?_ ?_
    · rw [← Subgroup.zpowers_eq_closure, zpowers_circleLoop]
    · rintro x rfl
      exact h
  · intro x
    refine ⟨fun _ => (zpowersHom G x).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom, ?_⟩
    show zpowersHom G x (Circle.fundamentalGroupEquiv 1 _) = x
    rw [fundamentalGroupEquiv_circleLoop]
    simp

section Stacks

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The objects of `G//G` are the elements of `G`, with its topology. -/
theorem nonempty_adjointQuotientStack_homeomorph :
    Nonempty ((adjointQuotientStack G).carrier ≃ₜ G) :=
  ⟨⟨(ActionCategory.objEquiv (ConjAct G) G).symm, continuous_induced_dom, continuous_induced_rng.2 continuous_id⟩⟩

/-- The arrows of `G//G` are the pairs of elements of `G`, with the product topology. -/
theorem exists_adjointQuotientStack_arrow_inducing :
    ∃ f : Arrow (adjointQuotientStack G).carrier → G × G, Function.Bijective f ∧
      Topology.IsInducing f := by
  refine ⟨conjugationPair G, ⟨?_, fun p => ?_⟩, ⟨rfl⟩⟩
  · rintro ⟨⟨⟨⟩, a⟩, ⟨⟨⟩, b⟩, ⟨g, hg⟩⟩ ⟨⟨⟨⟩, a'⟩, ⟨⟨⟩, b'⟩, ⟨g', hg'⟩⟩ h
    obtain rfl : g = g' := congrArg Prod.fst h
    obtain rfl : a = a' := congrArg Prod.snd h
    obtain rfl : b = b' := hg.symm.trans hg'
    rfl
  · exact ⟨@Arrow.mk (ActionCategory (ConjAct G) G) Groupoid.toCategory
      (ActionCategory.objEquiv (ConjAct G) G p.2)
      (ActionCategory.objEquiv (ConjAct G) G (ConjAct.toConjAct p.1 • p.2))
      ⟨ConjAct.toConjAct p.1, rfl⟩, rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- At the base point `1` of the circle, the based groupoid maps to `G//G` by the holonomy around
the generating loop. -/
def circleBasedToAdjoint : BasedHolonomyGroupoid Circle (fun _ : Unit => (1 : Circle)) G
    isBasepointSet_circle ⥤ ActionCategory (ConjAct G) G where
  obj x := ActionCategory.objEquiv _ _ (circleHolonomy G (ActionCategory.back x))
  map {x y} f := ⟨(show Unit → ConjAct G from f.val) (), by
    have hf : (show Unit → ConjAct G from f.val) • ActionCategory.back x =
        ActionCategory.back y := f.2
    change (show Unit → ConjAct G from f.val) () • circleHolonomy G (ActionCategory.back x) =
      circleHolonomy G (ActionCategory.back y)
    rw [← hf, map_smulₛₗ]
    rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The representation of `π₁(S¹, 1)` that sends the generating loop to `a`. -/
def circleRepresentation (a : G) : RepVariety Circle (fun _ : Unit => 1) G :=
  fun _ => (zpowersHom G a).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom

/-- The inverse `G//G → M_{S¹}`: to `a` the flat connection of monodromy `a`, to a conjugation
the gauge transformation that is constant on the circle. -/
def adjointToModuli : ActionCategory (ConjAct G) G ⥤ HolonomyGroupoid Circle G where
  obj a := ⟨ofRepresentation (fun _ : Unit => (1 : Circle)) isBasepointSet_circle
    (circleRepresentation G (ActionCategory.back a))⟩
  map {a b} f := by
    let g : G := ConjAct.ofConjAct (show ConjAct G from f.val)
    refine ⟨NatIso.ofComponents (fun _ =>
      { hom := g, inv := g⁻¹, hom_inv_id := inv_mul_cancel g, inv_hom_id := mul_inv_cancel g })
      fun {x y} γ => ?_⟩
    let u : G := ActionCategory.back a
    let v : G := ActionCategory.back b
    have hf : g * u * g⁻¹ = v := by
      have h : (show ConjAct G from f.val) • u = v := f.property
      exact (ConjAct.smul_def _ _).symm.trans h
    have key : ∀ (u v : G), g * u * g⁻¹ = v → ∀ n : ℤ, g * u ^ n = v ^ n * g := fun u v h n => by
      rw [← h, conj_zpow, inv_mul_cancel_right]
    exact key _ _ hf _
  map_id _ := by apply Core.hom_ext; rfl
  map_comp _ _ := by apply Core.hom_ext; rfl

omit [IsTopologicalGroup G] [TopologicalSpace G] in
/-- The connection with monodromy `a` has holonomy `a` around the circle. -/
theorem circleHolonomy_adjointToModuli (a : ActionCategory (ConjAct G) G) :
    circleHolonomy G (fun i => basedHolonomy ((adjointToModuli G).obj a).of
      (fun _ : Unit => (1 : Circle)) i) = ActionCategory.back a := by
  have key : circleHolonomy G (circleRepresentation G (ActionCategory.back a)) =
      ActionCategory.back a := by
    show zpowersHom G (ActionCategory.back a) (Circle.fundamentalGroupEquiv 1 _) = _
    rw [fundamentalGroupEquiv_circleLoop]
    simp
  refine (basedHolonomy_ofRepresentation _ (circleRepresentation G (ActionCategory.back a)) ()
    _).trans (Eq.trans ?_ key)
  have hc : ∀ u v : ℤ, (ActionCategory.back a ^ u)⁻¹ * ActionCategory.back a ^ v *
      ActionCategory.back a ^ u = ActionCategory.back a ^ v := fun u v => by group
  exact hc _ _

/-- The inverse `G//G → M_{S¹}`, between the two stacks. -/
abbrev stackInverse : (adjointQuotientStack G).carrier ⥤ (moduliStack Circle G).carrier :=
  adjointToModuli G

/-- The inverse `G//G → M_{S¹}` is continuous on elements of `G` and on pairs of them. -/
theorem continuous_adjointToModuli :
    Continuous (stackInverse G).obj ∧ Continuous (stackInverse G).mapArrow.obj := by
  have hobj : Continuous (adjointToModuli G).obj :=
    continuous_induced_rng.2 (continuous_pi fun γ =>
      (continuous_zpow _).comp (continuous_induced_dom (f := ActionCategory.back)))
  have ht := isTopologicalGroupoid_conjugation G
  refine ⟨hobj, continuous_induced_rng.2 ?_⟩
  exact ((hobj.comp ht.continuous_left).prodMk
    ((hobj.comp ht.continuous_right).prodMk (continuous_pi fun _ =>
      (continuous_induced_dom (f := conjugationPair G)).fst)))

/-- The isomorphism `M_{S¹} ≅ G//G`: the holonomy around the circle is an equivalence of groupoids
that is continuous in both directions, on objects and on arrows. -/
theorem exists_moduliStack_circle_equivalence :
    ∃ e : (moduliStack Circle G).carrier ≌ (adjointQuotientStack G).carrier,
      Continuous e.functor.obj ∧ Continuous e.functor.mapArrow.obj ∧
        Continuous e.inverse.obj ∧ Continuous e.inverse.mapArrow.obj := by
  let F : HolonomyGroupoid Circle G ⥤ ActionCategory (ConjAct G) G :=
    evalAtBasepoints (fun _ : Unit => (1 : Circle)) G isBasepointSet_circle ⋙
      circleBasedToAdjoint G
  have h₁ : (circleBasedToAdjoint G).IsEquivalence :=
    { faithful := ⟨fun {x y} f g h => Subtype.ext (funext fun _ => congrArg Subtype.val h)⟩
      full := ⟨fun {x y} f => by
        refine ⟨⟨fun _ => (show ConjAct G from f.val), ?_⟩, rfl⟩
        apply (bijective_circleHolonomy G).1
        change circleHolonomy G ((fun _ : Unit => (show ConjAct G from f.val)) •
          ActionCategory.back x) = circleHolonomy G (ActionCategory.back y)
        rw [map_smulₛₗ]
        exact f.2⟩
      essSurj := ⟨fun z => by
        obtain ⟨ρ, hρ⟩ := (bijective_circleHolonomy G).2 (ActionCategory.back z)
        refine ⟨ActionCategory.objEquiv _ _ ρ, ⟨eqToIso ?_⟩⟩
        exact (ActionCategory.objEquiv (ConjAct G) G).symm.injective hρ⟩ }
  have h₂ : (evalAtBasepoints (fun _ : Unit => (1 : Circle)) G
      isBasepointSet_circle).IsEquivalence :=
    { faithful := evalAtBasepoints_faithful isBasepointSet_circle
      full := evalAtBasepoints_full isBasepointSet_circle
      essSurj := evalAtBasepoints_essSurj isBasepointSet_circle }
  have hF : F.IsEquivalence := Functor.isEquivalence_trans _ _
  let j : adjointToModuli G ⋙ F ≅ 𝟭 _ := NatIso.ofComponents
    (fun a => eqToIso ((ActionCategory.objEquiv (ConjAct G) G).symm.injective
      (circleHolonomy_adjointToModuli G a)))
    fun {a b} f => by
      apply Subtype.ext
      have he : ∀ {x y : ActionCategory (ConjAct G) G} (h : x = y),
          Subtype.val (eqToHom h : x ⟶ y) = (1 : ConjAct G) := fun h => by subst h; rfl
      rw [eqToIso.hom, eqToIso.hom]
      simp only [Functor.comp_map, Functor.id_map]
      rw [ActionCategory.comp_val, ActionCategory.comp_val, he, he]
      exact (one_mul (M := ConjAct G) _).trans (mul_one (M := ConjAct G) _).symm
  let i : F.inv ≅ adjointToModuli G :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight j.symm F.inv ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ F.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
  refine ⟨F.asEquivalence.changeInverse i, ?_, ?_, continuous_adjointToModuli G⟩
  · have h : Continuous fun f : HolonomyGroupoid Circle G => transport f :=
      continuous_induced_dom
    exact continuous_induced_rng.2 ((continuous_apply (Arrow.mk
      (show FundamentalGroupoid.mk (1 : Circle) ⟶ FundamentalGroupoid.mk 1 from
        Path.Homotopic.Quotient.mk circleGenerator))).comp h)
  · have hrec : Continuous fun f : Arrow (HolonomyGroupoid Circle G) =>
        (f.left, f.right, gauge f) := continuous_induced_dom
    have h : Continuous fun f : HolonomyGroupoid Circle G => transport f :=
      continuous_induced_dom
    refine continuous_induced_rng.2 ?_
    exact ((continuous_apply (FundamentalGroupoid.mk (1 : Circle))).comp hrec.snd.snd).prodMk
      ((continuous_apply (Arrow.mk
        (show FundamentalGroupoid.mk (1 : Circle) ⟶ FundamentalGroupoid.mk 1 from
          Path.Homotopic.Quotient.mk circleGenerator))).comp (h.comp hrec.fst))

/-- For one base point in each path component, `M_M` is equivalent to the product of the action
groupoids `Hom(π₁(M, mᵢ), G) // G`. -/
theorem moduliStack_equiv_based (M : Type) [TopologicalSpace M] {ι : Type} (m : ι → M)
    (hm : IsBasepointSet m) :
    Nonempty ((moduliStack M G).carrier ≌ BasedHolonomyGroupoid M m G hm) :=
  moduli_equiv_basedModuliStack M m G hm

/-- The connection on a space with parallel transport `c(y) c(x)⁻¹` from `x` to `y`. -/
def gaugeTrivial {M : Type} [TopologicalSpace M] (c : M → G) : (moduliStack M G).carrier :=
  (⟨{ obj := fun _ => SingleObj.star G
      map := fun {x y} _ => c y.as * (c x.as)⁻¹
      map_id := fun x => mul_inv_cancel (c x.as)
      map_comp := fun {x y z} _ _ => by
        show c z.as * (c x.as)⁻¹ = (c z.as * (c y.as)⁻¹) * (c y.as * (c x.as)⁻¹)
        group }⟩ : HolonomyGroupoid M G)

/-- Flat connections vary continuously: the circle is mapped continuously and not constantly to
the flat connections on the line. -/
theorem exists_continuous_nonconstant :
    ∃ f : Circle → (moduliStack ℝ Circle).carrier, Continuous f ∧ ¬ ∃ c, ∀ t, f t = c := by
  classical
  refine ⟨fun t => gaugeTrivial Circle fun x => if x = 0 then 1 else t,
    continuous_induced_rng.2 (continuous_pi fun γ => ?_), ?_⟩
  · change Continuous fun t : Circle =>
      (if γ.right.as = 0 then 1 else t) * (if γ.left.as = 0 then 1 else t)⁻¹
    split_ifs <;> fun_prop
  · rintro ⟨c, hc⟩
    have hne : Circle.exp Real.pi ≠ 1 := fun h => by
      have h' := congrArg (fun z : Circle => (z : ℂ).re) h
      simp at h'
      norm_num at h'
    have h := congrArg (fun F : HolonomyGroupoid ℝ Circle => transport F
      (Arrow.mk (show FundamentalGroupoid.mk (0 : ℝ) ⟶ FundamentalGroupoid.mk 1 from
        Path.Homotopic.Quotient.mk (PathConnectedSpace.joined 0 1).somePath)))
      ((hc (Circle.exp Real.pi)).trans (hc 1).symm)
    apply hne
    simpa [transport, gaugeTrivial] using h

/-- Flat connections with values in a Hausdorff group are separated by their parallel
transports. -/
theorem t2Space_moduliStack (M : Type) [TopologicalSpace M] [T2Space G] :
    T2Space (moduliStack M G).carrier := by
  refine (Topology.IsEmbedding.t2Space (f := (transport : HolonomyGroupoid M G → _))
    ⟨⟨rfl⟩, fun F F' h => ?_⟩ :)
  obtain ⟨F⟩ := F
  obtain ⟨F'⟩ := F'
  congr 1
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := Unit) _ _) fun a b f => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrFun h (Arrow.mk f)

/-- In an abelian group conjugation moves nothing: no arrow joins two different objects. -/
theorem eq_of_hom_of_commGroup (H : Type) [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] (x y : (adjointQuotientStack H).carrier) (f : x ⟶ y) : x = y := by
  obtain ⟨⟨⟩, a⟩ := x
  obtain ⟨⟨⟩, b⟩ := y
  obtain ⟨g, hg⟩ := f
  have h : (show ConjAct H from g) • (show H from a) = (show H from b) := hg
  rw [ConjAct.smul_def, mul_inv_cancel_comm] at h
  obtain rfl : a = b := h
  rfl

end Stacks

end FlatConnectionModuliStackSanity

end ModuliStackTests

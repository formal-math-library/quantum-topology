import Canon.AlgebraicGeometry.Hitchin.Map
import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.GLTwo
import Canon.Lemmas.ComplementaryLemmas.CategoricalQuotient
import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier.Sanity
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj
open AlgebraicGeometry

namespace HitchinMapSanity

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}

section HitchinMap

section Agreement

variable {G Z Y : Over X}

/-- Agreement of `ChevalleyQuotient`'s law with its inline form: `χ` is a categorical
quotient iff it is invariant and every invariant map to a scheme over `X` factors uniquely.
Catalogue: rt-con-hitchin-map. -/
theorem isCategoricalQuotient_iff_factors (act : G ⊗ Z ⟶ Z) (φ : Z ⟶ Y) :
    IsCategoricalQuotient act φ ↔ act ≫ φ = snd G Z ≫ φ ∧
      ∀ {W : Over X} (ψ : Z ⟶ W), act ≫ ψ = snd G Z ≫ ψ → ∃! f : Y ⟶ W, φ ≫ f = ψ :=
  ComplementaryLemmas.isCategoricalQuotient_iff_existsUnique

end Agreement

/-- Uniqueness in the Chevalley quotient: two maps out of `A//𝒢` that agree after `χ` are equal.
Catalogue: rt-con-hitchin-map. -/
theorem chevalleyQuotient_hom_ext (Q : A.ChevalleyQuotient) {Z : Over X} {g g' : Q.quot ⟶ Z}
    (h : Q.map ≫ g = Q.map ≫ g') : g = g' :=
  (((isCategoricalQuotient_iff_factors _ _).1 Q.isCategoricalQuotient).2 (Q.map ≫ g)
    (by rw [reassoc_of% Q.isCategoricalQuotient.invariant])).unique rfl h.symm

/-- Reuse: the Hitchin base of a Chevalley quotient is `Hitchin.Base`'s `hitchinBase` at `A//𝒢`
(nt-def-hitchin-base), `T ↦ Hom_X(X ×_S T, A//𝒢)` with pull-back.
Catalogue: rt-con-hitchin-map. -/
theorem chevalleyHitchinBase_eq_hitchinBase (Q : A.ChevalleyQuotient) :
    chevalleyHitchinBase p Q = hitchinBase p Q.quot :=
  rfl

/-- Helper (torus case): for a trivial action of `𝒢` on `A`, `𝟙 : A → A` is a Chevalley quotient
(`𝔱//T = 𝔱`). -/
abbrev trivialChevalleyQuotient (h : ModObj.smul (M := 𝒢) (X := A.tot) = snd 𝒢 A.tot) :
    A.ChevalleyQuotient where
  quot := A.tot
  map := 𝟙 _
  isCategoricalQuotient := ComplementaryLemmas.isCategoricalQuotient_id h

/-- The Hitchin section pulled back to the torsor `P` is `χ ∘ θ`.
Catalogue: rt-con-hitchin-map. -/
theorem proj_hitchin (Q : A.ChevalleyQuotient) (a : HiggsStack p A) :
    a.toBun.torsor.proj ≫ a.hitchin Q = a.sec ≫ Q.map := by
  have := a.toBun.torsor.flat; have := a.toBun.torsor.surjective
  have := a.toBun.torsor.locallyOfFinitePresentation
  apply Over.OverMorphism.ext
  simp only [HiggsStack.hitchin, Over.comp_left, Over.homMk_left]
  generalize_proofs
  exact @EffectiveEpi.fac _ _ _ _ _ _ (by infer_instance) _ (by assumption)

/-- The point of the Hitchin map at `(P, θ)`, pulled back to `P`, is `χ ∘ θ`.
Catalogue: rt-con-hitchin-map. -/
theorem proj_hitchinMap (Q : A.ChevalleyQuotient) (a : HiggsStack p A) :
    a.toBun.torsor.proj ≫ (((hitchinMap p Q).obj a).unop.2 :
      (Over.pullback p).obj a.toBun.base ⟶ Q.quot) = a.sec ≫ Q.map :=
  proj_hitchin Q a

/-- Torus case: for a trivial adjoint action and `χ = 𝟙`, the Hitchin map is `θ` itself
(`Hitch(X) = H⁰(𝔱 ⊗ ω)`).
Catalogue: rt-con-hitchin-map. -/
theorem proj_hitchinMap_trivial (h : ModObj.smul (M := 𝒢) (X := A.tot) = snd 𝒢 A.tot)
    (a : HiggsStack p A) :
    a.toBun.torsor.proj ≫ (((hitchinMap p (trivialChevalleyQuotient h)).obj a).unop.2 :
      (Over.pullback p).obj a.toBun.base ⟶ A.tot) = a.sec :=
  (proj_hitchinMap _ a).trans (Category.comp_id _)

/-- The zero Higgs field goes to the point `χ(0)` of the Hitchin base.
Catalogue: rt-con-hitchin-map. -/
theorem hitchin_eq_of_sec_eq_zero (Q : A.ChevalleyQuotient) (a : HiggsStack p A)
    (h0 : a.sec = toUnit _ ≫ ζ[A.tot]) : a.hitchin Q = toUnit _ ≫ ζ[A.tot] ≫ Q.map := by
  have := a.toBun.torsor.flat; have := a.toBun.torsor.surjective
  have := a.toBun.torsor.locallyOfFinitePresentation
  have e : a.toBun.torsor.proj ≫ a.hitchin Q =
      a.toBun.torsor.proj ≫ (toUnit _ ≫ ζ[A.tot] ≫ Q.map) := by
    rw [proj_hitchin, h0, Category.assoc, ← Category.assoc a.toBun.torsor.proj,
      toUnit_unique (a.toBun.torsor.proj ≫ toUnit _) (toUnit _)]
  apply Over.OverMorphism.ext
  rw [← cancel_epi a.toBun.torsor.proj.left]
  exact congrArg CommaMorphism.left e

end HitchinMap

section Fiber

/-- A family in the Hitchin fibre over `b` has Hitchin section the pull-back of `b`.
Catalogue: rt-con-hitchin-fibration. -/
theorem hitchinFiber_hitchin {Q : A.ChevalleyQuotient} {T : Over S}
    {b : (Over.pullback p).obj T ⟶ Q.quot} (x : hitchinFiber p Q b) :
    (Over.pullback p).map x.hom.unop.val.unop ≫ b = x.left.hitchin Q :=
  x.hom.unop.property

/-- Every Higgs pair lies in the Hitchin fibre over its own Hitchin point.
Catalogue: rt-con-hitchin-fibration. -/
theorem exists_hitchinFiber (Q : A.ChevalleyQuotient) (a : HiggsStack p A) :
    ∃ x : hitchinFiber p Q (a.hitchin Q), x.left = a :=
  ⟨CostructuredArrow.mk (𝟙 ((hitchinMap p Q).obj a)), rfl⟩

/-- Exclusion: a pair `a` lies in the fibre over `b ∈ Hitch(X)(T)`, `T` its own base, with identity
base map (an object `CostructuredArrow.mk f` of `hitchinFiber p Q b` over `a`, `f` with base `𝟙`)
iff `b` is its Hitchin section; so over its own base it lies in exactly one fibre.
Catalogue: rt-con-hitchin-fibration. -/
theorem exists_hitchinFiber_id_iff (Q : A.ChevalleyQuotient) (a : HiggsStack p A)
    (b : (Over.pullback p).obj a.toBun.base ⟶ Q.quot) :
    (∃ f : (hitchinMap p Q).obj a ⟶
        op ((chevalleyHitchinBase p Q).elementsMk (op a.toBun.base) b),
      f.unop.val = 𝟙 _) ↔ b = a.hitchin Q := by
  constructor
  · rintro ⟨f, hf⟩
    have h2 : (chevalleyHitchinBase p Q).map f.unop.val b = a.hitchin Q :=
      f.unop.property
    rw [hf] at h2
    exact (Functor.map_id_apply _ _ _).symm.trans h2
  · rintro rfl
    exact ⟨𝟙 _, rfl⟩

/-- Torus case: for a trivial adjoint action (`χ = 𝟙`), a pair `(P, θ)` lies in the fibre over
`b` with identity base map iff `b` pulled back to `P` is `θ`.
Catalogue: rt-con-hitchin-fibration. -/
theorem exists_hitchinFiber_id_iff_of_trivial
    (h : ModObj.smul (M := 𝒢) (X := A.tot) = snd 𝒢 A.tot) (a : HiggsStack p A)
    (b : (Over.pullback p).obj a.toBun.base ⟶ A.tot) :
    (∃ f : (hitchinMap p (trivialChevalleyQuotient h)).obj a ⟶
        op ((chevalleyHitchinBase p (trivialChevalleyQuotient h)).elementsMk
          (op a.toBun.base) b),
      f.unop.val = 𝟙 _) ↔ a.toBun.torsor.proj ≫ b = a.sec := by
  rw [exists_hitchinFiber_id_iff]
  have := a.toBun.torsor.flat; have := a.toBun.torsor.surjective
  have := a.toBun.torsor.locallyOfFinitePresentation
  have ht : a.toBun.torsor.proj ≫ a.hitchin (trivialChevalleyQuotient h) = a.sec :=
    (proj_hitchin _ a).trans (Category.comp_id _)
  constructor
  · rintro rfl
    exact ht
  · intro hb
    apply Over.OverMorphism.ext
    rw [← cancel_epi a.toBun.torsor.proj.left]
    exact congrArg CommaMorphism.left (hb.trans ht.symm)

/-- A pair with zero Higgs field lies in the fibre `h⁻¹(χ(0))` (easiest case of `Nilp ⊆ h⁻¹(0)`).
Catalogue: rt-con-hitchin-fibration. -/
theorem exists_hitchinFiber_zero (Q : A.ChevalleyQuotient) (a : HiggsStack p A)
    (h0 : a.sec = toUnit _ ≫ ζ[A.tot]) :
    ∃ x : hitchinFiber p Q (T := a.toBun.base) (toUnit _ ≫ ζ[A.tot] ≫ Q.map), x.left = a := by
  rw [← hitchin_eq_of_sec_eq_zero Q a h0]
  exact exists_hitchinFiber Q a

end Fiber

section Cameral

variable {W : Type*} [Group W] [Finite W]

/-- The cameral cover of `(P, θ)` is the pull-back of `ω ⊗ 𝔱 → A//𝒢` along the Hitchin section.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isPullback_cameralCover {Q : A.ChevalleyQuotient} (D : Q.CameralPresentation W)
    (a : HiggsStack p A) :
    IsPullback (pullback.fst D.cover.V.hom (a.hitchin Q).left) (a.cameralCover D).V.hom
      D.cover.V.hom (a.hitchin Q).left :=
  IsPullback.of_hasPullback _ _

/-- A point of the cameral cover maps, through `ω ⊗ 𝔱 ↪ ω ⊗ 𝔤^∨` and `χ`, to the Hitchin point
below it.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem cameralCover_incl_map {Q : A.ChevalleyQuotient} (D : Q.CameralPresentation W)
    (a : HiggsStack p A) :
    pullback.fst D.cover.V.hom (a.hitchin Q).left ≫ D.incl.left ≫ Q.map.left =
      (a.cameralCover D).V.hom ≫ (a.hitchin Q).left := by
  rw [D.incl_map]
  exact pullback.condition

/-- `A//𝒢` is determined as the `W`-quotient of `ω ⊗ 𝔱`: maps out of it agree if they agree on
`ω ⊗ 𝔱`.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem cameralPresentation_hom_ext {Q : A.ChevalleyQuotient} (D : Q.CameralPresentation W)
    {Z : Scheme.{u}} {g g' : Q.quot.left ⟶ Z} (h : D.cover.V.hom ≫ g = D.cover.V.hom ≫ g') :
    g = g' :=
  (D.isQuotient (D.cover.V.hom ≫ g) fun w => by
    rw [← Category.assoc, Over.w (D.cover.ρ w)]).unique rfl h.symm

/-- The maximal torus fixes the points of `ω ⊗ 𝔱`.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem torus_smul_incl {Q : A.ChevalleyQuotient} (D : Q.CameralPresentation W) :
    (D.torus.incl ⊗ₘ D.incl) ≫ ModObj.smul (M := 𝒢) (X := A.tot) = snd _ _ ≫ D.incl :=
  (D.exists_incl_iff D.incl).1 ⟨𝟙 _, Category.id_comp _⟩

/-- How a section acts on `ω ⊗ 𝔱` can be seen locally. -/
theorem actsAs_of_cover {U 𝔱 : Over X} (i : 𝔱 ⟶ A.tot) (n : U ⟶ 𝒢) (w : 𝔱 ⟶ 𝔱)
    (h : ∀ u : U.left, ∃ V : U.left.Opens, u ∈ V ∧
      HiggsCoefficient.ActsAs i (Over.homMk V.ι ≫ n : Over.mk (V.ι ≫ U.hom) ⟶ 𝒢) w) :
    HiggsCoefficient.ActsAs i n w := by
  choose V hV hw using h
  let 𝒰 : U.left.OpenCover := U.left.openCoverOfIsOpenCover V <|
    TopologicalSpace.IsOpenCover.mk <|
      top_le_iff.1 fun u _ => TopologicalSpace.Opens.mem_iSup.2 ⟨u, hV u⟩
  refine Over.OverMorphism.ext (Scheme.Cover.hom_ext (𝒰.pullback₁ (fst U 𝔱).left) _ _ fun u => ?_)
  let Z : Over X := Over.mk (pullback.fst (fst U 𝔱).left (V u).ι ≫ (U ⊗ 𝔱).hom)
  let z : Z ⟶ U ⊗ 𝔱 := Over.homMk (pullback.fst (fst U 𝔱).left (V u).ι)
  let v : Z ⟶ Over.mk ((V u).ι ≫ U.hom) := Over.homMk (pullback.snd (fst U 𝔱).left (V u).ι) (by
    change _ ≫ _ ≫ _ = _ ≫ _
    rw [← pullback.condition_assoc, Over.w])
  have hv : z ≫ fst U 𝔱 = v ≫ Over.homMk (V u).ι := Over.OverMorphism.ext pullback.condition
  have key : z ≫ (n ⊗ₘ i) ≫ ModObj.smul (M := 𝒢) (X := A.tot) = z ≫ snd U 𝔱 ≫ w ≫ i := by
    have h1 := lift v (z ≫ snd U 𝔱) ≫= hw u
    rw [lift_snd_assoc, Category.assoc, lift_map_assoc, ← reassoc_of% hv] at h1
    rw [← h1, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  exact congrArg CommaMorphism.left key

/-- If `W` is trivial the normalizer of the maximal torus is the torus itself. So no trivial `W`
presents the quotient of a group with a non-trivial Weyl group.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem mem_torus_of_subsingleton [Subsingleton W] {Q : A.ChevalleyQuotient}
    (D : Q.CameralPresentation W) {U : Over X} (n : U ⟶ 𝒢)
    (hn : n ∈ (GroupScheme.normalizer D.torus.incl).obj (op U)) : n ∈ D.torus.points U := by
  refine D.mem_torus_of_actsAs n hn (actsAs_of_cover _ _ _ fun u => ?_)
  obtain ⟨V, w, hV, hw⟩ := D.exists_actsAs n hn u
  rw [Subsingleton.elim w 1, map_one] at hw
  exact ⟨V, hV, (CategoryTheory.Functor.map_id (Over.map Q.quot.hom) D.cover.V) ▸ hw⟩

/-- A commutative group is its own maximal torus, so it is a torus if it has a cameral presentation.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isTorus_of_isCommMonObj [IsCommMonObj 𝒢] {Q : A.ChevalleyQuotient}
    (D : Q.CameralPresentation W) : GroupScheme.IsTorus ⟨𝒢⟩ := by
  have := D.isCommMonObj_torus
  obtain ⟨g, hg⟩ := D.mem_torus_of_centralizer (𝟙 𝒢) fun _ _ _ => mul_comm _ _
  have hm : Mono D.torus.incl := by
    have := D.torus.isClosedImmersion
    exact Over.mono_of_mono_left _
  let e : D.torus.X ≅ 𝒢 := ⟨D.torus.incl, g, (cancel_mono D.torus.incl).1 (by
    rw [Category.assoc]
    exact (congrArg (D.torus.incl ≫ ·) hg).trans ((Category.comp_id _).trans
      (Category.id_comp _).symm)), hg⟩
  have : IsMonHom e.hom := D.torus.isMonHom
  obtain ⟨Y, f, h1, h2, h3, n, ⟨i⟩⟩ := D.isTorus
  exact ⟨Y, f, h1, h2, h3, n,
    ⟨(Over.pullback f).mapCommGrp.mapIso (CommGrp.mkIso' e).symm ≪≫ i⟩⟩

/-- The group `μ₂` over `ℚ` is commutative and no torus. So no quotient by it has a cameral
presentation.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isEmpty_cameralPresentation_mu
    {S : Scheme.{0}} {p : Spec (.of ℚ) ⟶ S}
    {A : HiggsCoefficient p (GroupScheme.mu (Spec (.of ℚ)) 2).X} (Q : A.ChevalleyQuotient)
    (W : Type*) [Group W] [Finite W] : IsEmpty (Q.CameralPresentation W) :=
  ⟨fun D => by
    have h := isTorus_of_isCommMonObj D
    exact GroupScheme.not_isTorus_mu_two_rat h⟩

/-- The shear map on the sheet `w`, followed by the first projection, is the action of `w`
(`(w, x) ↦ w · x`); fails for a shear map that ignores the action or swaps the two factors.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem shearMap_fst {B : Scheme.{u}} (E : Action (Over B) W) (w : W) :
    Sigma.ι (fun _ : W => E.V.left) w ≫ shearMap E ≫ pullback.fst _ _ = (E.ρ w).left := by
  rw [shearMap, Sigma.ι_desc_assoc]
  exact pullback.lift_fst _ _ _

/-- The shear map on the sheet `w`, followed by the second projection, is the identity
(`(w, x) ↦ x`); fails for a shear map with the two factors swapped.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem shearMap_snd {B : Scheme.{u}} (E : Action (Over B) W) (w : W) :
    Sigma.ι (fun _ : W => E.V.left) w ≫ shearMap E ≫ pullback.snd _ _ = 𝟙 _ := by
  rw [shearMap, Sigma.ι_desc_assoc]
  exact pullback.lift_snd _ _ _

/-- Freeness: in a `W`-torsor, two distinct elements of `W` acting alike force it to be empty;
fails for a torsor notion without the shear isomorphism (one sheet with trivial action).
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isEmpty_of_isFiniteGroupTorsor_of_ρ_eq {B : Scheme.{u}} {E : Action (Over B) W}
    (hE : IsFiniteGroupTorsor E) {w₁ w₂ : W} (hne : w₁ ≠ w₂) (h : E.ρ w₁ = E.ρ w₂) :
    IsEmpty E.V.left := by
  have := hE.isIso_shearMap
  have e : Sigma.ι (fun _ : W => E.V.left) w₁ = Sigma.ι (fun _ : W => E.V.left) w₂ := by
    rw [← cancel_mono (shearMap E)]
    apply pullback.hom_ext <;> simp [shearMap, h]
  exact isEmpty_of_commSq_sigmaι_of_ne (g := fun _ : W => E.V.left) (a := 𝟙 _) (b := 𝟙 _)
    ⟨by rw [e]⟩ hne

/-- Exclusion: for `W` nontrivial and `A//𝒢` nonempty, `W` does not act trivially on the `ω ⊗ 𝔱` of
any cameral presentation (the generic `W`-torsor would have one sheet, not `|W|`).
Catalogue: rt-con-hitchin-integrable-system. -/
theorem cameralPresentation_not_trivial_action [Nontrivial W] {Q : A.ChevalleyQuotient}
    [Nonempty Q.quot.left] (D : Q.CameralPresentation W) : ¬ ∀ w, D.cover.ρ w = 𝟙 _ := by
  intro h
  obtain ⟨w, hw⟩ := exists_ne (1 : W)
  have hE : (((Over.pullback D.generic.ι).mapAction W).obj D.cover).ρ w =
      (((Over.pullback D.generic.ι).mapAction W).obj D.cover).ρ 1 := by
    change (Over.pullback D.generic.ι).map (D.cover.ρ w) =
      (Over.pullback D.generic.ι).map (D.cover.ρ 1)
    rw [h, h]
  have := isEmpty_of_isFiniteGroupTorsor_of_ρ_eq D.isFiniteGroupTorsor_generic hw hE
  obtain ⟨x, hx⟩ := D.dense_generic.nonempty
  have := D.isFiniteGroupTorsor_generic.surjective
  obtain ⟨y, -⟩ := (((Over.pullback D.generic.ι).mapAction W).obj D.cover).V.hom.surjective
    (⟨x, hx⟩ : D.generic)
  exact IsEmpty.false y

/-- Exclusion of the trivial presentation: for `W` nontrivial and `A//𝒢` nonempty, there is no
cameral presentation with `ω ⊗ 𝔱 = A//𝒢` carrying the trivial `W`-action, whatever `incl`.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem not_exists_cameralPresentation_trivial [Nontrivial W] {Q : A.ChevalleyQuotient}
    [Nonempty Q.quot.left] :
    ¬ ∃ D : Q.CameralPresentation W, D.cover = Action.trivial W (Over.mk (𝟙 Q.quot.left)) := by
  rintro ⟨D, hD⟩
  exact cameralPresentation_not_trivial_action D fun w => by rw [hD]; rfl

/-- `W`-trivial case: for `W` trivial the quotient map `ω ⊗ 𝔱 → A//𝒢` is an isomorphism.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isIso_cover_hom_of_subsingleton [Subsingleton W] {Q : A.ChevalleyQuotient}
    (D : Q.CameralPresentation W) : IsIso D.cover.V.hom := by
  have hinv : ∀ w : W, (D.cover.ρ w).left ≫ 𝟙 D.cover.V.left = 𝟙 _ := fun w => by
    rw [Subsingleton.elim w 1]
    simp
  obtain ⟨g, hg, -⟩ := D.isQuotient (𝟙 _) hinv
  exact ⟨⟨g, hg, cameralPresentation_hom_ext D (by rw [reassoc_of% hg, Category.comp_id])⟩⟩

/-- For `W` trivial the cameral cover of every pair is `X ×_S T` itself (its
structure map is an isomorphism).
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isIso_cameralCover_of_subsingleton [Subsingleton W] {Q : A.ChevalleyQuotient}
    (D : Q.CameralPresentation W) (a : HiggsStack p A) : IsIso (a.cameralCover D).V.hom := by
  have := isIso_cover_hom_of_subsingleton D
  change IsIso (pullback.snd D.cover.V.hom (a.hitchin Q).left)
  infer_instance

/-- Exclusion of non-torsors: for `W` trivial, a `W`-torsor `E → B` is an isomorphism. Fails for a
torsor notion without flatness: a surjective monomorphism such as `Spec k ↪ Spec k[ε]/(ε²)` has
diagonal an isomorphism, so its shear map is one, yet it is not an isomorphism.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isIso_of_isFiniteGroupTorsor_of_subsingleton [Subsingleton W] {B : Scheme.{u}}
    {E : Action (Over B) W} (hE : IsFiniteGroupTorsor E) : IsIso E.V.hom := by
  have := hE.flat; have := hE.locallyOfFinitePresentation; have := hE.isIso_shearMap
  have h : pullback.fst E.V.hom E.V.hom = pullback.snd _ _ := by
    rw [← cancel_epi (shearMap E)]
    apply Sigma.hom_ext
    intro w
    rw [Subsingleton.elim w 1, shearMap, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, pullback.lift_fst,
      pullback.lift_snd, Action.ρ_one]
    rfl
  have : Mono E.V.hom := ⟨fun g g' e => by
    rw [← pullback.lift_fst g g' e, h, pullback.lift_snd]⟩
  have := IsOpenImmersion.of_flat_of_mono E.V.hom
  exact (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, hE.surjective⟩

/-- A `W`-torsor pulls back to a `W`-torsor along any base change `B' → B`. -/
theorem isFiniteGroupTorsor_of_isPullback {B B' : Scheme.{u}} {E : Action (Over B) W}
    {E' : Action (Over B') W} (φ : E'.V.left ⟶ E.V.left) (g : B' ⟶ B)
    (hφ : IsPullback φ E'.V.hom E.V.hom g) (hρ : ∀ w, (E'.ρ w).left ≫ φ = φ ≫ (E.ρ w).left)
    (hE : IsFiniteGroupTorsor E) : IsFiniteGroupTorsor E' := by
  have := hE.surjective; have := hE.flat; have := hE.locallyOfFinitePresentation
  have := hE.isIso_shearMap
  refine ⟨MorphismProperty.of_isPullback hφ ‹Surjective E.V.hom›,
    MorphismProperty.of_isPullback hφ ‹Flat E.V.hom›,
    MorphismProperty.of_isPullback hφ ‹LocallyOfFinitePresentation E.V.hom›, ?_⟩
  let s : ∀ w : W, E.V.left ⟶ pullback E.V.hom E.V.hom := fun w =>
    pullback.lift (E.ρ w).left (𝟙 _) (by rw [Over.w (E.ρ w), Category.id_comp])
  let s' : ∀ w : W, E'.V.left ⟶ pullback E'.V.hom E'.V.hom := fun w =>
    pullback.lift (E'.ρ w).left (𝟙 _) (by rw [Over.w (E'.ρ w), Category.id_comp])
  let m : pullback E'.V.hom E'.V.hom ⟶ pullback E.V.hom E.V.hom :=
    pullback.map _ _ _ _ φ φ g hφ.w.symm hφ.w.symm
  have hm₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ φ := pullback.lift_snd _ _ _
  have hs₁ : ∀ w, s w ≫ pullback.fst _ _ = (E.ρ w).left := fun w => pullback.lift_fst _ _ _
  have hs₂ : ∀ w, s w ≫ pullback.snd _ _ = 𝟙 _ := fun w => pullback.lift_snd _ _ _
  have hs₁' : ∀ w, s' w ≫ pullback.fst _ _ = (E'.ρ w).left := fun w => pullback.lift_fst _ _ _
  have hs₂' : ∀ w, s' w ≫ pullback.snd _ _ = 𝟙 _ := fun w => pullback.lift_snd _ _ _
  let c : Cofan (fun _ : W => E.V.left) := Cofan.mk _ s
  have hc : IsColimit c := (coproductIsCoproduct _).ofIsoColimit
    (Cofan.ext (asIso (shearMap E)) fun w => by simp [shearMap, c, s])
  let c' : Cofan (fun _ : W => E'.V.left) := Cofan.mk _ s'
  have hsq : ∀ w, IsPullback (s' w) φ m (s w) := fun w => by
    refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
      (fun t => t.fst ≫ pullback.snd _ _) (fun t => ?_) (fun t => ?_) (fun t k hk _ => ?_))
    · apply pullback.hom_ext
      · simp only [Category.assoc, hm₁, reassoc_of% hs₁', hρ, hs₁]
      · simp only [Category.assoc, hm₂, reassoc_of% hs₂', hs₂, Category.comp_id]
    · have ht := t.condition
      apply pullback.hom_ext
      · simp only [Category.assoc, hs₁']
        apply hφ.hom_ext
        · simp only [Category.assoc]
          rw [hρ, ← reassoc_of% hm₂, ← hm₁, reassoc_of% ht, reassoc_of% ht, reassoc_of% hs₂,
            hs₁]
        · simp only [Category.assoc, Over.w (E'.ρ w)]
          rw [← pullback.condition]
      · simp only [Category.assoc, hs₂', Category.comp_id]
    · have ht := t.condition
      simp only [Category.assoc]
      rw [← hm₂, reassoc_of% ht, hs₂, Category.comp_id]
    · rw [← hk, Category.assoc, hs₂', Category.comp_id]
  obtain ⟨hc'⟩ := FinitaryPreExtensive.isUniversal_finiteCoproducts hc c'
    (Discrete.natTrans fun _ => φ) m (by ext ⟨w⟩; exact (hsq w).w.symm)
    (NatTrans.Equifibered.of_discrete _) (fun ⟨w⟩ => hsq w)
  have e : shearMap E' = ((coproductIsCoproduct _).coconePointUniqueUpToIso hc').hom := by
    apply Sigma.hom_ext
    intro w
    rw [shearMap, Sigma.ι_desc]
    exact ((coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hc' ⟨w⟩).symm
  rw [e]
  infer_instance

omit [Finite W] in
/-- The pulled-back action, followed by the first projection. -/
private lemma mapAction_ρ_left_fst {B B' : Scheme.{u}} (f : B' ⟶ B) (E : Action (Over B) W)
    (w : W) : ((((Over.pullback f).mapAction W).obj E).ρ w).left ≫ pullback.fst E.V.hom f =
      pullback.fst E.V.hom f ≫ (E.ρ w).left :=
  pullback.lift_fst _ _ _

omit [Finite W] in
/-- The pulled-back action, followed by the second projection. -/
private lemma mapAction_ρ_left_snd {B B' : Scheme.{u}} (f : B' ⟶ B) (E : Action (Over B) W)
    (w : W) : ((((Over.pullback f).mapAction W).obj E).ρ w).left ≫ pullback.snd E.V.hom f =
      pullback.snd E.V.hom f :=
  pullback.lift_snd _ _ _

/-- The action on the cameral cover restricted to an open `V`, on the `ω ⊗ 𝔱` factor. -/
private lemma cameral_ρ_fst {Q : A.ChevalleyQuotient} (D : Q.CameralPresentation W)
    (a : HiggsStack p A) (V : ((Over.pullback p).obj a.toBun.base).left.Opens) (w : W) :
    ((((Over.pullback V.ι).mapAction W).obj (a.cameralCover D)).ρ w).left ≫
        pullback.fst (pullback.snd D.cover.V.hom (a.hitchin Q).left) V.ι ≫
          pullback.fst D.cover.V.hom (a.hitchin Q).left =
      pullback.fst (pullback.snd D.cover.V.hom (a.hitchin Q).left) V.ι ≫
        pullback.fst D.cover.V.hom (a.hitchin Q).left ≫ (D.cover.ρ w).left :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pullback.fst D.cover.V.hom (a.hitchin Q).left)
      (mapAction_ρ_left_fst V.ι (a.cameralCover D) w))).trans
    ((Category.assoc _ _ _).trans
      (congrArg (fun k => pullback.fst (pullback.snd D.cover.V.hom (a.hitchin Q).left) V.ι ≫ k)
        (mapAction_ρ_left_fst _ D.cover w)))

/-- The action on the cameral cover restricted to an open `V`, on the `V` factor. -/
private lemma cameral_ρ_snd {Q : A.ChevalleyQuotient} (D : Q.CameralPresentation W)
    (a : HiggsStack p A) (V : ((Over.pullback p).obj a.toBun.base).left.Opens) (w : W) :
    ((((Over.pullback V.ι).mapAction W).obj (a.cameralCover D)).ρ w).left ≫
        pullback.snd (pullback.snd D.cover.V.hom (a.hitchin Q).left) V.ι =
      pullback.snd (pullback.snd D.cover.V.hom (a.hitchin Q).left) V.ι :=
  mapAction_ρ_left_snd V.ι (a.cameralCover D) w

/-- The cameral cover is a `W`-torsor over the preimage `h⁻¹(U)` of the generic locus `U` under
the Hitchin section `h`.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isFiniteGroupTorsor_cameralCover {Q : A.ChevalleyQuotient} (D : Q.CameralPresentation W)
    (a : HiggsStack p A) :
    IsFiniteGroupTorsor (((Over.pullback ((a.hitchin Q).left ⁻¹ᵁ D.generic).ι).mapAction W).obj
      (a.cameralCover D)) := by
  let hU := (a.hitchin Q).left ∣_ D.generic
  have hw : pullback.fst (pullback.snd D.cover.V.hom (a.hitchin Q).left)
        ((a.hitchin Q).left ⁻¹ᵁ D.generic).ι ≫ pullback.fst _ _ ≫ D.cover.V.hom =
      pullback.snd _ _ ≫ hU ≫ D.generic.ι := by
    rw [morphismRestrict_ι, pullback.condition, ← pullback.condition_assoc]
  let φ := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ hU)
    (by simpa only [Category.assoc] using hw)
  refine isFiniteGroupTorsor_of_isPullback
    (E := ((Over.pullback D.generic.ι).mapAction W).obj D.cover)
    φ hU ?_ ?_ D.isFiniteGroupTorsor_generic
  · have t : IsPullback (φ ≫ pullback.fst D.cover.V.hom D.generic.ι)
        (pullback.snd (pullback.snd D.cover.V.hom (a.hitchin Q).left)
          ((a.hitchin Q).left ⁻¹ᵁ D.generic).ι) D.cover.V.hom (hU ≫ D.generic.ι) := by
      rw [show φ ≫ pullback.fst D.cover.V.hom D.generic.ι = _ from pullback.lift_fst _ _ _,
        morphismRestrict_ι]
      exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)
    exact IsPullback.of_right t (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  · intro w
    have hφ₁ : φ ≫ pullback.fst D.cover.V.hom D.generic.ι = _ := pullback.lift_fst _ _ _
    have hφ₂ : φ ≫ pullback.snd D.cover.V.hom D.generic.ι = _ := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · erw [Category.assoc, hφ₁, Category.assoc, mapAction_ρ_left_fst D.generic.ι D.cover w,
        ← Category.assoc φ, hφ₁, Category.assoc]
      exact cameral_ρ_fst D a _ w
    · erw [Category.assoc, hφ₂, Category.assoc, mapAction_ρ_left_snd D.generic.ι D.cover w, hφ₂]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ hU) (cameral_ρ_snd D a _ w))

end Cameral

section HitchinGroup

/-- The fibre `Γ(𝔤_P ⊗ ω)` of `Hitch_𝒢` at `P` is exactly the `𝒢`-equivariant maps `P → A`.
Catalogue: rt-con-hitchin-fibers-hitchin-bundle-group-scheme. -/
theorem mem_twistedSections_iff {Y : Over X} (P : Scheme.Torsor 𝒢 Y) (θ : P.tot ⟶ A.tot) :
    θ ∈ P.twistedSections A ↔ IsModHom 𝒢 θ := by
  simp only [Scheme.Torsor.twistedSections, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply,
    sub_eq_zero, AddMonoidHom.mk'_apply]
  exact ⟨fun h => ⟨h⟩, fun h => h.smul_hom⟩

/-- The elements of `Hitch_𝒢` over a point `P` of `Bun_𝒢` are `𝒢`-equivariant maps `P → A`.
Catalogue: rt-con-hitchin-fibers-hitchin-bundle-group-scheme. -/
theorem isModHom_of_mem_hitchinGroup (a : Bun p 𝒢) (x : (Bun.hitchinGroup p A).obj (op a)) :
    IsModHom 𝒢 (Subtype.val x : a.torsor.tot ⟶ A.tot) :=
  (mem_twistedSections_iff a.torsor _).1 (Subtype.property x)

/-- Restriction in `Hitch_𝒢` along a morphism `f : P' → P` of bundles is pull-back of sections,
`θ ↦ θ ∘ f_tot`; in particular it is injective when `f_tot` is an epimorphism (e.g. the base change
of `P` along a flat cover). Fails for a zero or constant restriction.
Catalogue: rt-con-hitchin-fibers-hitchin-bundle-group-scheme. -/
theorem hitchinGroup_map_injective {a b : Bun p 𝒢} (f : a ⟶ b) [Epi (Bun.Hom.tot f)] :
    Function.Injective ((Bun.hitchinGroup p A).map f.op).hom := fun x y hxy => by
  have hv : Bun.Hom.tot f ≫ (Subtype.val x : b.torsor.tot ⟶ A.tot) = Bun.Hom.tot f ≫ y.val :=
    congrArg Subtype.val hxy
  exact Subtype.ext ((cancel_epi _).1 hv)

/-- Degenerate case (zero coefficient): if `A` is terminal over `X` (`𝔤 = 0` or `ω = 0`), every
fibre `Γ(𝔤_P ⊗ ω)` of `Hitch_𝒢` is a point.
Catalogue: rt-con-hitchin-fibers-hitchin-bundle-group-scheme. -/
theorem subsingleton_hitchinGroup_obj_of_isTerminal (hA : IsTerminal A.tot) (a : Bun p 𝒢) :
    Subsingleton ((Bun.hitchinGroup p A).obj (op a)) :=
  ⟨fun _ _ => Subtype.ext (hA.hom_ext _ _)⟩

/-- Torus case: for a trivial action on `A`, `Γ(𝔤_P ⊗ ω)` is the `𝒢`-invariant maps `P → A`
(sections of the untwisted bundle `𝔱 ⊗ ω`).
Catalogue: rt-con-hitchin-fibers-hitchin-bundle-group-scheme. -/
theorem mem_twistedSections_iff_of_trivial (h : ModObj.smul (M := 𝒢) (X := A.tot) = snd 𝒢 A.tot)
    {Y : Over X} (P : Scheme.Torsor 𝒢 Y) (θ : P.tot ⟶ A.tot) :
    θ ∈ P.twistedSections A ↔ ModObj.smul (M := 𝒢) (X := P.tot) ≫ θ = snd 𝒢 P.tot ≫ θ := by
  simp only [Scheme.Torsor.twistedSections, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply,
    sub_eq_zero, AddMonoidHom.mk'_apply, h, whiskerLeft_snd]

end HitchinGroup

section Degenerate

/-- The base `X = Spec ℤ` of the degenerate witnesses. -/
abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The trivial group scheme `𝒢 = X` acts on the zero bundle `A = X` (the only map). -/
instance zeroBundleModObj : ModObj (𝟙_ (Over specZ)) (𝟙_ (Over specZ)) where
  smul := toUnit _
  one_smul := toUnit_unique _ _
  mul_smul := toUnit_unique _ _

/-- The scalars `𝔸¹_X` act on the zero bundle `A = X` (the only map). -/
instance zeroBundleScalarAction : ModObj (affineLineOver specZ) (𝟙_ (Over specZ)) where
  smul := toUnit _
  one_smul := toUnit_unique _ _
  mul_smul := toUnit_unique _ _

/-- The zero Higgs coefficient `A = 0` of the trivial group over `Spec ℤ`. -/
def zeroHiggsCoefficient : HiggsCoefficient (𝟙 specZ) (𝟙_ (Over specZ)) where
  tot := 𝟙_ (Over specZ)
  smul_add := toUnit_unique _ _
  smul_zero := toUnit_unique _ _
  scalar_smul_add := toUnit_unique _ _
  scalar_smul_comm := toUnit_unique _ _
  add_smul := toUnit_unique _ _
  form T :=
    { toFun _ := 1
      invFun _ := toUnit T
      left_inv _ := toUnit_unique _ _
      right_inv _ := Subtype.ext (toUnit_unique _ _) }
  form_comp _ _ := toUnit_unique _ _
  form_add _ _ := Subtype.ext (toUnit_unique _ _)
  form_smul _ _ := toUnit_unique _ _
  form_scalar _ _ _ _ := toUnit_unique _ _

/-- Degenerate Chevalley quotient: `0 // 1 = 0` over `Spec ℤ`, `χ = 𝟙`. -/
def zeroChevalleyQuotient : zeroHiggsCoefficient.ChevalleyQuotient :=
  trivialChevalleyQuotient (toUnit_unique _ _)

/-- Test (degenerate): the Hitchin base of the zero Chevalley quotient over `X = S = Spec ℤ`
has, at `T = Spec ℤ`, exactly one point, the map `X ×_S T → 0` (`Hitch(X) = H⁰(X, 0) = 0`):
its cardinality is `1`, i.e. it is nonempty (existence) and a subsingleton (uniqueness). A junk
base (the empty functor) has cardinality `0` there, so this excludes it.
Catalogue: rt-con-hitchin-map. -/
theorem chevalleyHitchinBase_zero_obj :
    Nat.card ((chevalleyHitchinBase (𝟙 specZ) zeroChevalleyQuotient).obj
      (op (Over.mk (𝟙 specZ)))) = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => toUnit_unique _ _⟩, ⟨toUnit _⟩⟩

/-- For a trivial group `W`, a `W`-scheme whose structure map is an isomorphism is a
`W`-torsor. -/
theorem isFiniteGroupTorsor_of_isIso {B : Scheme.{u}} {W : Type*} [Group W] [Finite W]
    [Subsingleton W] (E : Action (Over B) W) (hE : IsIso E.V.hom) : IsFiniteGroupTorsor E := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    ⟨⟨pullback.fst _ _ ≫ Sigma.ι (fun _ : W => E.V.left) 1, ?_, ?_⟩⟩⟩
  · apply Sigma.hom_ext
    intro w
    rw [Subsingleton.elim w 1]
    simp only [shearMap, Sigma.ι_desc_assoc, Category.comp_id]
    exact (pullback.lift_fst_assoc _ _ _ _).trans (by simp)
  · apply pullback.hom_ext
    · simp [shearMap, pullback.lift_fst]
    · have h : pullback.fst E.V.hom E.V.hom = pullback.snd _ _ :=
        (cancel_mono E.V.hom).1 pullback.condition
      simp [shearMap, h, pullback.lift_snd]

/-- Where `𝒢` acts trivially every section acts as the identity. -/
theorem actsAs_of_trivial (h : ModObj.smul (M := 𝒢) (X := A.tot) = snd 𝒢 A.tot) {U 𝔱 : Over X}
    (i : 𝔱 ⟶ A.tot) (n : U ⟶ 𝒢) {w : 𝔱 ⟶ 𝔱} (hw : w = 𝟙 𝔱) :
    HiggsCoefficient.ActsAs i n w := by
  rw [HiggsCoefficient.ActsAs, h, tensorHom_snd, hw, Category.id_comp]

/-- For a torus `𝒢` that acts trivially on `A`, the maximal torus is `𝒢`, the Weyl group is trivial
and `ω ⊗ 𝔱` is all of `A`. -/
def torusCameralPresentation [IsCommMonObj 𝒢] (h𝒢 : GroupScheme.IsTorus ⟨𝒢⟩)
    (h : ModObj.smul (M := 𝒢) (X := A.tot) = snd 𝒢 A.tot) :
    (trivialChevalleyQuotient h).CameralPresentation (Equiv.Perm (Fin 1)) where
  torus := { X := 𝒢, incl := 𝟙 𝒢, isClosedImmersion := inferInstanceAs (IsClosedImmersion (𝟙 _)) }
  isTorus := h𝒢
  mem_torus_of_centralizer g _ := ⟨g, Category.comp_id g⟩
  cover := Action.trivial (Equiv.Perm (Fin 1)) (Over.mk (𝟙 A.tot.left))
  incl := Over.homMk (𝟙 A.tot.left) rfl
  isClosedImmersion_incl := inferInstanceAs (IsClosedImmersion (𝟙 A.tot.left))
  incl_map := Category.id_comp _
  exists_incl_iff f := by
    refine iff_of_true ⟨Over.homMk f.left ((congrArg (f.left ≫ ·) (Category.id_comp _)).trans
      (Over.w f)), Over.OverMorphism.ext (Category.comp_id _)⟩ ?_
    rw [h, tensorHom_snd]
  exists_normalizer w := ⟨Over.mk (𝟙 X), 1, inferInstanceAs (Flat (𝟙 X)),
    inferInstanceAs (Surjective (𝟙 X)), inferInstanceAs (LocallyOfFinitePresentation (𝟙 X)),
    fun T f t => ⟨_, (Category.comp_id _).symm⟩,
    actsAs_of_trivial h _ _ (CategoryTheory.Functor.map_id _ _)⟩
  exists_actsAs n _ u :=
    ⟨⊤, 1, trivial, actsAs_of_trivial h _ _ (CategoryTheory.Functor.map_id _ _)⟩
  mem_torus_of_actsAs n _ _ := ⟨n, Category.comp_id n⟩
  isQuotient f _ := ⟨f, Category.id_comp f, fun g hg => (Category.id_comp g).symm.trans hg⟩
  generic := ⊤
  dense_generic := by simp
  isFiniteGroupTorsor_generic := by
    refine isFiniteGroupTorsor_of_isIso _ ?_
    change IsIso (pullback.snd (𝟙 A.tot.left) (⊤ : A.tot.left.Opens).ι)
    infer_instance

end Degenerate

section GeneralLinear

open ComplementaryLemmas.CameralPresentation

variable {k : Type u} [Field k] {S : Scheme.{u}} {q : Spec (.of k) ⟶ S} {t : Γ(Spec (.of k), ⊤)}
  (ht : ComplementaryLemmas.HiggsForms.IsCoordinate q t)

/-- At the generic point of the line over a field `F` the forms are the multiples of `dt`. The group
`GL₂` acts by conjugation on the `2 × 2` matrices of forms, with trace and determinant as quotient.
The diagonal torus is maximal, `ω ⊗ 𝔱` are the diagonal matrices, and `W` permutes the two diagonal
entries.
Catalogue: nt-con-hitchin-integrable-system. -/
theorem nonempty_cameralPresentation_generalLinear (F : Type u) [Field F]
    (h : (2 : RatFunc F) ≠ 0) :
    Nonempty ((chevalleyQuotient (ComplementaryLemmas.HiggsForms.isCoordinate_ratFunc
      F)).CameralPresentation (Equiv.Perm (Fin 2))) :=
  ⟨cameralPresentation _ h⟩

/-- For `GL₂`, the fibre of `ω ⊗ 𝔱` over the trace `s` and the determinant `p` has a rational point
exactly if the polynomial `a ^ 2 - s a + p` has a root.
Catalogue: nt-con-hitchin-integrable-system. -/
theorem exists_comp_cover_eq_iff (h : (2 : k) ≠ 0) (s p : k) :
    (∃ x : Spec (.of k) ⟶ (cameralPresentation ht h).cover.V.left,
      x ≫ (cameralPresentation ht h).cover.V.hom =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) ![s, p]).toRingHom)) ↔
      ∃ a : k, a ^ 2 - s * a + p = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective x
    have e := congrArg CommRingCat.Hom.hom (Spec.map_injective ((Spec.map_comp _ _).trans hx))
    have h0 := congrArg (fun f => f (.X 0)) e
    have h1 := congrArg (fun f => f (.X 1)) e
    change φ (sumProdHom k (.X 0)) = MvPolynomial.aeval (R := k) ![s, p] (.X 0) at h0
    change φ (sumProdHom k (.X 1)) = MvPolynomial.aeval (R := k) ![s, p] (.X 1) at h1
    rw [sumProdHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h0 h1
    have h0' : φ (.X 0) + φ (.X 1) = s := (map_add φ.hom _ _).symm.trans h0
    have h1' : φ (.X 0) * φ (.X 1) = p := (map_mul φ.hom _ _).symm.trans h1
    exact ⟨φ (.X 0), by rw [← h0', ← h1']; ring⟩
  · rintro ⟨a, ha⟩
    refine ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) ![a, s - a]).toRingHom), ?_⟩
    refine (Spec.map_comp _ _).symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) ?_)
    change ((MvPolynomial.aeval (R := k) ![a, s - a]).comp (sumProdHom k)).toRingHom = _
    congr 1
    ext i
    fin_cases i
    · simp [sumProdHom]
    · simpa [sumProdHom] using (by linear_combination -ha : a * (s - a) = p)

end GeneralLinear

section GaussianTorsor

open scoped TensorProduct

/-- The Gaussian field `ℚ(i) = ℚ[ω]/(ω² + 1)`, as Mathlib's quadratic algebra. -/
abbrev gaussianRat : Type := QuadraticAlgebra ℚ (-1) 0

/-- `i² = -1` in `ℚ(i)`. -/
theorem gaussianRat_omega_mul_omega :
    (QuadraticAlgebra.omega : gaussianRat) * QuadraticAlgebra.omega = -1 := by
  rw [QuadraticAlgebra.omega_mul_omega_eq_add]
  simp

/-- `u ∈ ℤˣ = {±1}` acts on `ℚ(i)` by `i ↦ u i` (`-1` is complex conjugation). -/
def gaussianConj (u : ℤˣ) : gaussianRat →ₐ[ℚ] gaussianRat :=
  QuadraticAlgebra.lift ⟨((u : ℤ) : ℚ) • QuadraticAlgebra.omega, by
    rw [smul_mul_smul_comm, gaussianRat_omega_mul_omega]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩

/-- `σ_u(i) = u i`. -/
theorem gaussianConj_omega (u : ℤˣ) :
    gaussianConj u QuadraticAlgebra.omega = ((u : ℤ) : ℚ) • QuadraticAlgebra.omega := by
  rw [gaussianConj, QuadraticAlgebra.lift_apply_apply]
  simp

/-- `σ_{uv} = σ_u ∘ σ_v`. -/
theorem gaussianConj_mul (u v : ℤˣ) :
    gaussianConj (u * v) = (gaussianConj u).comp (gaussianConj v) := by
  apply QuadraticAlgebra.algHom_ext
  rw [AlgHom.comp_apply, gaussianConj_omega, gaussianConj_omega, map_smul, gaussianConj_omega,
    smul_smul]
  push_cast
  ring_nf

/-- `σ_1 = id`. -/
theorem gaussianConj_one : gaussianConj 1 = AlgHom.id ℚ gaussianRat := by
  apply QuadraticAlgebra.algHom_ext
  rw [gaussianConj_omega]
  simp

/-- The ring map `ℚ(i) ⊗_ℚ ℚ(i) → ∏_{u ∈ ℤˣ} ℚ(i)`, `a ⊗ b ↦ (σ_u(a) · b)_u`. -/
def gaussianShear : gaussianRat ⊗[ℚ] gaussianRat →ₐ[ℚ] (ℤˣ → gaussianRat) :=
  Algebra.TensorProduct.productMap (AlgHom.pi gaussianConj)
    (AlgHom.pi fun _ => AlgHom.id ℚ gaussianRat)

/-- `gaussianShear (a ⊗ b) u = σ_u(a) · b`. -/
theorem gaussianShear_tmul (a b : gaussianRat) (u : ℤˣ) :
    gaussianShear (a ⊗ₜ b) u = gaussianConj u a * b := by
  simp [gaussianShear, Algebra.TensorProduct.productMap_apply_tmul]

/-- `gaussianShear` is onto: `(x, y)` at `(1, -1)` is hit by
`½(1 - i ⊗ i)(1 ⊗ x) + ½(1 + i ⊗ i)(1 ⊗ y)`. -/
theorem gaussianShear_surjective : Function.Surjective gaussianShear := by
  intro f
  refine ⟨((1 / 2 : ℚ) • (1 - QuadraticAlgebra.omega ⊗ₜ QuadraticAlgebra.omega)) *
      (1 ⊗ₜ f 1) + ((1 / 2 : ℚ) • (1 + QuadraticAlgebra.omega ⊗ₜ QuadraticAlgebra.omega)) *
      (1 ⊗ₜ f (-1)), ?_⟩
  funext u
  simp only [map_add, map_mul, map_smul, map_sub, Algebra.TensorProduct.one_def,
    Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, gaussianShear_tmul, map_one,
    gaussianConj_omega, smul_mul_assoc, gaussianRat_omega_mul_omega, one_mul]
  rcases Int.units_eq_one_or u with rfl | rfl <;>
  · simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul,
      neg_neg, sub_neg_eq_add, sub_self, add_neg_cancel, smul_zero, zero_mul, add_zero,
      zero_add]
    rw [add_mul, one_mul, ← two_smul ℚ, smul_smul]
    norm_num

/-- `gaussianShear` is bijective (onto, between `ℚ`-spaces of dimension `4`). -/
theorem gaussianShear_bijective : Function.Bijective gaussianShear := by
  refine ⟨?_, gaussianShear_surjective⟩
  have h : Module.finrank ℚ (gaussianRat ⊗[ℚ] gaussianRat) =
      Module.finrank ℚ (ℤˣ → gaussianRat) := by
    rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype]
    simp [QuadraticAlgebra.finrank_eq_two]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := gaussianShear.toLinearMap)).2 gaussianShear_surjective

/-- The `ℤˣ`-scheme `Spec ℚ(i) → Spec ℚ`, `-1` acting by complex conjugation: the non-split
`S₂`-torsor of the Galois extension `ℚ(i)/ℚ` (it has no section over `Spec ℚ`, as `-1` is not a
square in `ℚ`). -/
def gaussianTorsor : Action (Over (Spec (CommRingCat.of ℚ))) ℤˣ where
  V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ gaussianRat)))
  ρ :=
    { toFun u := Over.homMk
        (Spec.map (CommRingCat.ofHom (gaussianConj u : gaussianRat →+* gaussianRat))) (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])
      map_one' := by
        apply Over.OverMorphism.ext
        rw [gaussianConj_one]
        exact Spec.map_id _
      map_mul' u v := by
        apply Over.OverMorphism.ext
        change Spec.map
            (CommRingCat.ofHom (gaussianConj (u * v) : gaussianRat →+* gaussianRat)) =
          Spec.map (CommRingCat.ofHom (gaussianConj v : gaussianRat →+* gaussianRat)) ≫
            Spec.map (CommRingCat.ofHom (gaussianConj u : gaussianRat →+* gaussianRat))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, mul_comm, gaussianConj_mul]
        rfl }

/-- The shear map of `Spec ℚ(i) → Spec ℚ` is `Spec` of
`ℚ(i) ⊗_ℚ ℚ(i) ≅ ∏_{ℤˣ} ℚ(i)`, `a ⊗ b ↦ (σ_u(a) b)_u`, through `∐ Spec = Spec ∏` and
`Spec ⊗ = ×_{Spec ℚ}`. -/
theorem shearMap_gaussianTorsor : shearMap gaussianTorsor =
    sigmaSpec (fun _ : ℤˣ => CommRingCat.of gaussianRat) ≫
      Spec.map (RingEquiv.toCommRingCatIso
        (AlgEquiv.ofBijective gaussianShear gaussianShear_bijective).toRingEquiv).hom ≫
      (pullbackSpecIso ℚ gaussianRat gaussianRat).inv := by
  apply Sigma.hom_ext
  intro w
  erw [shearMap, Sigma.ι_desc, ι_sigmaSpec_assoc]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    change Spec.map (CommRingCat.ofHom (gaussianConj w : gaussianRat →+* gaussianRat)) =
      (Spec.map _ ≫ Spec.map _ ≫ (pullbackSpecIso ℚ gaussianRat gaussianRat).inv) ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℚ gaussianRat)))
          (Spec.map (CommRingCat.ofHom (algebraMap ℚ gaussianRat)))
    rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    simp [gaussianShear_tmul]
  · rw [pullback.lift_snd]
    change 𝟙 (Spec (CommRingCat.of gaussianRat)) =
      (Spec.map _ ≫ Spec.map _ ≫ (pullbackSpecIso ℚ gaussianRat gaussianRat).inv) ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℚ gaussianRat)))
          (Spec.map (CommRingCat.ofHom (algebraMap ℚ gaussianRat)))
    rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
      ← Spec.map_comp, ← Spec.map_id]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    simp [gaussianShear_tmul]

/-- A torsor that is not trivial: `Spec ℚ(i) → Spec ℚ` with `S₂ = ℤˣ` acting by complex conjugation
is an fppf `ℤˣ`-torsor: faithfully flat and finitely presented (a finite field extension), with
shear map `Spec` of `ℚ(i) ⊗_ℚ ℚ(i) ≅ ℚ(i) × ℚ(i)`.
Catalogue: rt-con-hitchin-integrable-system. -/
theorem isFiniteGroupTorsor_gaussianTorsor : IsFiniteGroupTorsor gaussianTorsor := by
  have hff : (CommRingCat.ofHom (algebraMap ℚ gaussianRat)).hom.FaithfullyFlat := by
    rw [CommRingCat.hom_ofHom, RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  obtain ⟨hfl, hsu⟩ := (flat_and_surjective_SpecMap_iff _).2 hff
  refine ⟨hsu, hfl, ?_, ?_⟩
  · change LocallyOfFinitePresentation (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation), CommRingCat.hom_ofHom,
      RingHom.finitePresentation_algebraMap, ← Algebra.FinitePresentation.of_finiteType]
    infer_instance
  · have : IsIso (sigmaSpec (fun _ : ℤˣ => CommRingCat.of gaussianRat) ≫
        Spec.map (RingEquiv.toCommRingCatIso
          (AlgEquiv.ofBijective gaussianShear gaussianShear_bijective).toRingEquiv).hom ≫
        (pullbackSpecIso ℚ gaussianRat gaussianRat).inv) := inferInstance
    rw [shearMap_gaussianTorsor]
    exact this

end GaussianTorsor

end HitchinMapSanity

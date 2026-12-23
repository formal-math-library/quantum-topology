/-
The torus acts on the determinant line of the bundles with a fixed torus bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.FurtherNotions.BorelBundle.InducedFamilies
import Canon.Lemmas.FurtherNotions.BunDeterminant.Centre
import Canon.Lemmas.FurtherNotions.DetCohomology.GLTwoProjectiveLine
import Canon.Lemmas.FurtherNotions.SquareRootDet.Fibre
import Canon.Lemmas.SatakeTheory.TorusTorsors.SquareRoot

/-!
# The action of the torus on a determinant line

For a reductive group with a Borel subgroup `B` and maximal torus `T` the determinant bundle `det_G`
is constant on the stack `Bun_{N,F}` of `B`-torsors whose `T`-torsor is identified with `F`. A point
of `T` changes the identifications. For `GL₂` on the projective line and a suitable `F` this also
changes the isomorphism of `det_G` with the constant line.

## Main results

* `ComplementaryLemmas.exists_app_ne`: two identifications at which the isomorphism differs.
-/

noncomputable section

universe u v w v' w'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra HopfAlgebra.GLTwoBorelTorus FurtherNotions.BorelBundle FurtherNotions.BunCentre WithConv
open AlgebraicGeometry.DetCohomology (value)
open AlgebraicGeometry.Scheme (LineClass)

namespace ComplementaryLemmas

section StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L M : StackModule π}
  {a b : Y}

/-- If two arrows over one map of bases have the same comparison map for a module on a stack, then
also for an isomorphic module. -/
theorem heq_map_of_iso (e : L ≅ M) {f g : a ⟶ b} (h : π.map f = π.map g)
    (hL : HEq (L.map f) (L.map g)) : HEq (M.map f) (M.map g) := by
  have key {φ ψ : π.obj a ⟶ π.obj b} (h : φ = ψ)
      {m : (Scheme.Modules.pullback φ.left).obj (L.obj b) ⟶ L.obj a}
      {n : (Scheme.Modules.pullback ψ.left).obj (L.obj b) ⟶ L.obj a} (hm : HEq m n) :
      HEq ((Scheme.Modules.pullback φ.left).map (e.inv.app b) ≫ m ≫ e.hom.app a)
        ((Scheme.Modules.pullback ψ.left).map (e.inv.app b) ≫ n ≫ e.hom.app a) := by
    subst h hm
    rfl
  have conj (f : a ⟶ b) : M.map f =
      (Scheme.Modules.pullback (π.map f).left).map (e.inv.app b) ≫ L.map f ≫ e.hom.app a := by
    rw [← e.hom.naturality f, ← Functor.map_comp_assoc, ← StackModule.comp_app, e.inv_hom_id,
      StackModule.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [conj f, conj g]
  exact key h hL

/-- Comparison maps of an inverse image agree if those of the module do. -/
theorem heq_pullback_map {Z : Type w'} [Category.{v'} Z] {F : Z ⥤ Y} {a b : Z} {f g : a ⟶ b}
    {p q : F.obj a ⟶ F.obj b} (hp : F.map f = p) (hq : F.map g = q)
    (h : HEq (L.map p) (L.map q)) : HEq ((L.pullback F).map f) ((L.pullback F).map g) := by
  subst hp hq
  exact h

/-- Let a module on a stack be isomorphic to a constant one. If the isomorphism is the same at both
ends of an arrow over an identity, then the comparison map of the arrow is that of the identity. -/
theorem heq_map_of_app_heq {N : B.Modules} [N.IsQuasicoherent] (e : L ≅ StackModule.const π N)
    {f : a ⟶ b} (h : π.obj a = π.obj b) (hf : HEq (π.map f) (𝟙 (π.obj b)))
    (hL : HEq (L.obj a) (L.obj b)) (he : HEq (e.hom.app a) (e.hom.app b)) :
    HEq (L.map f) (L.map (𝟙 b)) := by
  have key {S T : Over B} (h : S = T) {φ : S ⟶ T} {ψ : T ⟶ T} (hφ : HEq φ ψ) {A : S.left.Modules}
      {A' : T.left.Modules} (hA : HEq A A') {E : A ⟶ (Scheme.Modules.pullback S.hom).obj N}
      {E' : A' ⟶ (Scheme.Modules.pullback T.hom).obj N} (hE : HEq E E') (_ : IsIso E')
      {m : (Scheme.Modules.pullback φ.left).obj A' ⟶ A}
      {n : (Scheme.Modules.pullback ψ.left).obj A' ⟶ A'} {p : φ.left ≫ T.hom = S.hom}
      {q : ψ.left ≫ T.hom = T.hom} (hm : (Scheme.Modules.pullback φ.left).map E' ≫
        (Scheme.Modules.pullbackComp φ.left T.hom).hom.app N ≫
          (Scheme.Modules.pullbackCongr p).hom.app N = m ≫ E)
      (hn : (Scheme.Modules.pullback ψ.left).map E' ≫
        (Scheme.Modules.pullbackComp ψ.left T.hom).hom.app N ≫
          (Scheme.Modules.pullbackCongr q).hom.app N = n ≫ E') : HEq m n := by
    subst h hφ hA hE
    obtain rfl : p = q := rfl
    exact heq_of_eq ((cancel_mono E).1 (hm.symm.trans hn))
  exact key h (hf.trans (heq_of_eq (π.map_id b).symm)) hL he (StackModule.isoApp e b).isIso_hom
    (e.hom.naturality f) (e.hom.naturality (𝟙 b))

end StackModule

section Borel

open AlgebraicGeometry.SchemeTorsor HopfAlgebra.BorelTorus LanglandsTheory.BunPicard

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {L : StackModule (Bun.toBase (C := C) (G := P.ambientGroup))}

/-- Let a module on `Bun_G` be constant on `Bun_{N,F}`, and let an automorphism of a `B`-torsor take
one identification of its `T`-torsor with `F` to another. If the isomorphism with the constant
module is the same at both, then the automorphism acts trivially on the module. -/
theorem heq_map_of_app_eq {F : SchemeTorsor P.torusGroup C} {M : (Spec (CommRingCat.of k)).Modules}
    [M.IsQuasicoherent] (e : L.pullback (fixedTorusToGroup P C F) ≅ StackModule.const _ M)
    {b : Bun C P.borelGroup} {φ : b ⟶ b} (hφ : φ.base = 𝟙 _) {h : b.torsor.tot ⟶ F.tot}
    (hh : InducesTorusTorsor (fst _ b.base) b.torsor F h)
    (hh' : InducesTorusTorsor (fst _ b.base) b.torsor F (φ.map.hom ≫ h))
    (he : (e.hom.app ⟨b, h, hh⟩ : L.obj ((borelToGroup P C).obj b) ⟶
      (Scheme.Modules.pullback b.base.hom).obj M) = e.hom.app ⟨b, φ.map.hom ≫ h, hh'⟩) :
    HEq (L.map ((borelToGroup P C).map φ)) (L.map (𝟙 ((borelToGroup P C).obj b))) := by
  let x : P.BunFixedTorus C F := ⟨b, h, hh⟩
  let Φ : (⟨b, φ.map.hom ≫ h, hh'⟩ : P.BunFixedTorus C F) ⟶ x := ⟨φ, rfl⟩
  exact (heq_map_of_app_heq e (f := Φ) rfl (heq_of_eq hφ) HEq.rfl (heq_of_eq he.symm)).trans
    (congr_arg_heq (fun t => L.map t) ((borelToGroup P C).map_id b))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

/-- The `B`-torsors induced from a family of `T`-torsors, with the `T`-torsors themselves and the
induced `G`-torsors. -/
@[reducible]
def splitInduced (a : Bun C P.torusGroup) : P.BunInduced C where
  bundle := (StatementNotions.inducedBundle C P.torusInclusion).obj a
  torusTorsor := a.torsor
  toTorus := toTorus hG P a.torsor
  inducesTorus := (inducesTorusTorsor_iff hG).2 (toTorus_spec hG P a.torsor).2
  groupTorsor := inducedAlong P.borelInclusion (inducedAlong P.torusInclusion a.torsor)
  toGroup := toInducedAlong P.borelInclusion (inducedAlong P.torusInclusion a.torsor)
  inducesGroup := ⟨(toInducedAlong_proj _ _).trans (Category.comp_id _).symm,
    act_toInducedAlong _ _⟩

/-- A map of families of `T`-torsors with the maps that it induces. -/
@[reducible]
def splitInducedMap {a b : Bun C P.torusGroup} (f : a ⟶ b) :
    splitInduced hG a ⟶ splitInduced hG b where
  bundle := (StatementNotions.inducedBundle C P.torusInclusion).map f
  torus := f
  group := (borelToGroup P C).map ((StatementNotions.inducedBundle C P.torusInclusion).map f)
  torus_base := rfl
  group_base := rfl
  hom_toTorus := toTorus_naturality hG f.map
  hom_toGroup := (toInducedAlong_inducedMapOver _).symm

include hG in
/-- If two modules on `Bun_G` and `Bun_T` agree on `Bun_B`, an automorphism of a family of
`T`-torsors that acts trivially on the one acts trivially on the other. -/
theorem heq_map_of_induced_iso {M : StackModule (Bun.toBase (C := C) (G := P.torusGroup))}
    (i : L.pullback (BunInduced.toBunGroupOverTorus (P := P)) ≅ M.pullback BunInduced.toBunTorus)
    {a : Bun C P.torusGroup} {τ : a ⟶ a} (hτ : τ.base = 𝟙 _)
    (h : HEq (L.map ((borelToGroup P C).map
        ((StatementNotions.inducedBundle C P.torusInclusion).map τ))) (L.map
          (𝟙 ((borelToGroup P C).obj ((StatementNotions.inducedBundle C P.torusInclusion).obj a))))) :
    HEq (M.map τ) (M.map (𝟙 a)) := by
  have e {x y : P.BunInduced C} (ψ : x ⟶ y) : BunInduced.toBunGroupOverTorus.map ψ = ψ.group :=
    Bun.Hom.withBase_eq (BunInduced.toBunGroup.map ψ) ψ.torus.base
      (ψ.torus_base.trans ψ.group_base.symm)
  exact heq_map_of_iso i (f := splitInducedMap hG τ) (g := 𝟙 (splitInduced hG a)) hτ
    (heq_pullback_map (e _) (e _) h)

variable {Y Y' Y'' : Over (Spec (CommRingCat.of k))} (q : Y' ⟶ Y)

/-- The `B`-torsor induced from an inverse image of a `T`-torsor maps to the `T`-torsor. -/
theorem inducesTorusTorsor_toTorus (F : SchemeTorsor P.torusGroup Y) :
    InducesTorusTorsor q (inducedAlong P.torusInclusion (F.pullback q)) F
      (toTorus hG P (F.pullback q) ≫ F.pullbackFst q) := by
  obtain ⟨-, h₁, h₂⟩ := toTorus_spec hG P (F.pullback q)
  refine (inducesTorusTorsor_iff hG).2 ⟨?_, ?_⟩
  · rw [Category.assoc, F.pullbackFst_proj, reassoc_of% h₁]
  · rw [reassoc_of% h₂, F.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]

variable {q} {p : Y'' ⟶ Y'} {E : SchemeTorsor P.borelGroup Y'} {E' : SchemeTorsor P.borelGroup Y''}
  {F : SchemeTorsor P.torusGroup Y} {h : E.tot ⟶ F.tot}

include hG in
/-- A map of `B`-torsors, followed by a map that induces a `T`-torsor, induces it too. -/
theorem inducesTorusTorsor_comp (m : MapOver p E' E) (hh : InducesTorusTorsor q E F h) :
    InducesTorusTorsor (p ≫ q) E' F (m.hom ≫ h) := by
  obtain ⟨h₁, h₂⟩ := (inducesTorusTorsor_iff hG).1 hh
  refine (inducesTorusTorsor_iff hG).2 ⟨?_, ?_⟩
  · rw [Category.assoc, h₁, m.isPullback.w_assoc]
  · rw [reassoc_of% m.act_hom, h₂, comp_lift_assoc]
    simp

include hG in
/-- Let two modules on `Bun_G` and `Bun_T` agree on `Bun_B`, and let an automorphism of a `T`-torsor
`F` act non-trivially on the second. Then there are a `B`-torsor and two identifications of its
`T`-torsor with `F` at which every isomorphism of the first with a constant module on `Bun_{N,F}`
differs. -/
theorem exists_app_ne_of_map_ne {M D : StackModule (Bun.toBase (C := C) (G := P.torusGroup))}
    (i : L.pullback (BunInduced.toBunGroupOverTorus (P := P)) ≅ M.pullback BunInduced.toBunTorus)
    (j : M ≅ D) {F : SchemeTorsor P.torusGroup C} {τ : Bun.ofTorsor F ⟶ Bun.ofTorsor F}
    (hτ : τ.base = 𝟙 _) (hD : ¬HEq (D.map τ) (D.map (𝟙 (Bun.ofTorsor F)))) :
    ∃ (b : Bun C P.borelGroup) (h h' : b.torsor.tot ⟶ F.tot)
      (hh : InducesTorusTorsor (fst _ b.base) b.torsor F h)
      (hh' : InducesTorusTorsor (fst _ b.base) b.torsor F h'),
      ∀ (N : (Spec (CommRingCat.of k)).Modules) [N.IsQuasicoherent]
        (e : L.pullback (fixedTorusToGroup P C F) ≅ StackModule.const _ N),
        (e.hom.app ⟨b, h, hh⟩ : L.obj ((borelToGroup P C).obj b) ⟶
          (Scheme.Modules.pullback b.base.hom).obj N) ≠ e.hom.app ⟨b, h', hh'⟩ := by
  let a := Bun.ofTorsor F
  let b : Bun C P.borelGroup := (StatementNotions.inducedBundle C P.torusInclusion).obj a
  let φ : b ⟶ b := (StatementNotions.inducedBundle C P.torusInclusion).map τ
  have hh : InducesTorusTorsor (fst C b.base) b.torsor F
      (toTorus hG P a.torsor ≫ F.pullbackFst (fst C a.base)) :=
    inducesTorusTorsor_toTorus hG (fst C a.base) F
  have hh' := inducesTorusTorsor_comp hG φ.map hh
  rw [whiskerLeft_fst] at hh'
  exact ⟨b, _, _, hh, hh', fun N _ e he => hD (heq_map_of_iso j (f := τ) (g := 𝟙 _) hτ
    (heq_map_of_induced_iso hG i hτ (heq_map_of_app_eq e hτ hh hh' he)))⟩

end Borel

/-- On a one-point scheme the square of a map of line bundles changes when the map is multiplied by
a function whose square is not one. -/
theorem tensorMap_ne {Y : Scheme.{u}} [Subsingleton Y] [Nonempty Y] {A A' : Y.Modules}
    (hA : A.IsInvertible) {m n : A' ⟶ A} (hm : IsIso m) {r : Γ(Y, ⊤)}
    (h : n = m ≫ Scheme.Modules.scale A r) (hr : r * r ≠ 1) :
    Scheme.Modules.tensorMap m m ≠ Scheme.Modules.tensorMap n n := by
  intro heq
  have := Scheme.Modules.tensorMap_isIso m m hm hm
  have hs : Scheme.Modules.scale (Scheme.Modules.tensorObj A A) (r * r) = 𝟙 _ := by
    rw [← cancel_epi (Scheme.Modules.tensorMap m m), Category.comp_id,
      ← Scheme.Modules.tensorMap_scale, ← Scheme.Modules.tensorMap_comp, ← h, heq]
  obtain ⟨U, hx, e, he⟩ := (hA.tensorObj hA).exists_frame (Classical.arbitrary Y)
  obtain rfl := Bun.eq_top_of_mem hx
  exact hr (Bun.eq_one_of_scale_eq_id he hs)

section Scalar

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} {g : WithConv (H →ₐ[k] k)} (hg : IsCentral H g)
  {V : FDComod.{u, u} k H} {c : k} (hV : pointOp V g = c • LinearMap.id) (hc : c ≠ 0)
  {L : C.left.Modules}
  {P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {h : IsAffineOpen (⊤ : P.base.left.Opens)}
  (b : DetCohomology.Resolution (Bun.twistedBundle V (Bun.perfectTwist L) P) ⟨⊤, h⟩)

include hV hc in
/-- If a central point acts on `V` as the scalar `c` and the cohomology of `V_P ⊗ L` is one line in
degree zero, then the point acts on the determinant `D(V_P ⊗ L)` as `c`. -/
theorem map_id_eq_map_centralMap_scale (h₀ : b.rank₀ = 1) (h₁ : b.rank₁ = 0) :
    (Bun.detCohomologyModule V L).map (𝟙 P) =
      (Bun.detCohomologyModule V L).map (centralMap hg P) ≫
        Scheme.Modules.scale _ (constantFunction P.base ⊤ c) := by
  have e (T : Over (Spec (CommRingCat.of k))) (U : T.left.Opens) :
      constantFunction T U c * constantFunction T U c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  rw [map_centralMap hg hV P L (e _ _)]
  refine congrArg (_ ≫ ·) (Scheme.Modules.hom_ext_of_generators (ι := PUnit.{1})
    (V := fun _ => (⊤ : P.base.left.Opens)) iSup_const
    (fun _ => DetCohomology.isGenerator_generator b) fun _ => ?_)
  let φ := detCohomologyMap (f := C.hom) (Scheme.Modules.scaleIso
    (Bun.twistedBundle V (Bun.perfectTwist L) P) _ _ (e (C ⊗ P.base) ⊤))
  let s := DetCohomology.generator b le_rfl
  obtain ⟨r, hr⟩ := (DetCohomology.bijective_smul_generator b le_rfl).2 (φ.app ⊤ s)
  have hv := value_detCohomologyMap_of_act (f := C.hom) (S := P.base)
    (Scheme.Modules.scaleIso (Bun.twistedBundle V (Bun.perfectTwist L) P) _ _
      (e (C ⊗ P.base) ⊤)) s le_rfl (b.restrict le_rfl) (e P.base ⊤)
    fun A m => scale_constantFunction_app c⁻¹ A ⊤ m
  have h1 : value s ⟨⊤, h⟩ le_rfl (b.restrict le_rfl) = 1 :=
    DetCohomology.generator_apply_self b le_rfl le_rfl
  have hself (t : Γ(P.base.left, ⊤)) : DetCohomology.resFun (le_refl ⊤) t = t :=
    ConcreteCategory.congr_hom (P.base.left.presheaf.map_id (Opposite.op ⊤)) t
  have hr' : r = constantFunction P.base ⊤ c := by
    have h2 : value (r • s) ⟨⊤, h⟩ le_rfl (b.restrict le_rfl) = r :=
      (congrArg₂ (· * ·) (hself r) h1).trans (mul_one r)
    rw [h1, show (b.restrict le_rfl).rank₀ = 1 from h₀, show (b.restrict le_rfl).rank₁ = 0 from h₁,
      pow_one, pow_zero, mul_one, mul_one] at hv
    exact h2.symm.trans
      ((congrArg (fun t => value t ⟨⊤, h⟩ le_rfl (b.restrict le_rfl)) hr).trans hv)
  exact hr.symm.trans (congrArg (· • s) (hr'.trans (hself _).symm))

include hV hc in
/-- If moreover `c² ≠ 1`, then the point acts non-trivially on the square of that determinant. -/
theorem tensor_map_centralMap_ne [Subsingleton P.base.left] [Nonempty P.base.left]
    (h₀ : b.rank₀ = 1) (h₁ : b.rank₁ = 0) (hc' : c * c ≠ 1) :
    ((Bun.detCohomologyModule V L).tensor (Bun.detCohomologyModule V L)).map (centralMap hg P) ≠
      ((Bun.detCohomologyModule V L).tensor (Bun.detCohomologyModule V L)).map (𝟙 P) := by
  let D := Bun.detCohomologyModule (C := C) V L
  have hD : (D.obj P).IsInvertible := Scheme.Modules.isInvertible_of_isGenerator fun x =>
    ⟨⊤, trivial, _, DetCohomology.isGenerator_generator b⟩
  intro heq
  have := hD.isVectorBundle.isIso_tensorPullback (Bun.toBase.map (centralMap hg P)).left
    hD.isVectorBundle
  refine tensorMap_ne (Y := P.base.left) hD (m := D.map (centralMap hg P)) (n := D.map (𝟙 P))
    (D.isIso_map _) (map_id_eq_map_centralMap_scale hg hV hc b h₀ h₁) ?_
    ((cancel_epi (Scheme.Modules.tensorPullback (Bun.toBase.map (centralMap hg P)).left
      (D.obj P) (D.obj P))).1 heq)
  rw [← map_mul, ← map_one (constantFunction P.base ⊤)]
  have : Nonempty (⊤ : P.base.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact fun h => hc' ((constantFunction P.base ⊤).injective h)

end Scalar

section GLTwo

open FurtherNotions (lineFrame lineFrame_restrict isQuasiIso_lineFrame_projectiveLine)

variable {k : Type} [Field k] [IsAlgClosed k]

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom
  StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- On the projective line there is a torsor of the torus of `GL₂` at which the cohomology of the
root line, twisted by a given line bundle, is one line in degree zero. -/
theorem exists_resolution_rootLine {θ : (projectiveLine k).left.Modules} (hθ : θ.IsInvertible) :
    ∃ (F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k))
      (h : IsAffineOpen (⊤ : (Bun.ofTorsor F).base.left.Opens))
      (b : DetCohomology.Resolution (Bun.twistedBundle (FDComod.character k ((1, -1) : ℤ × ℤ))
        (Bun.perfectTwist θ) (Bun.ofTorsor F)) ⟨⊤, h⟩), b.rank₀ = 1 ∧ b.rank₁ = 0 := by
  obtain ⟨F, hF⟩ := SplitTorus.exists_pushoutTorsor (k := k) (Y := projectiveLine k)
    (AddMonoidHom.fst ℤ ℤ) (StatementNotions.isLocallyFreeOfRank_one hθ.dual)
  obtain ⟨e⟩ := hF (1, -1)
  let e' := e ≪≫ Scheme.Modules.tensorUnitIso _
  let P := Bun.ofTorsor F
  let V := FDComod.character k ((1, -1) : ℤ × ℤ)
  let f := Limits.pullback.fst (projectiveLine k).hom P.base.hom
  have hV : (F.associatedBundle V).IsInvertible := hθ.dual.of_iso e'.symm
  have hc : LineClass.mk _ hV = (LineClass.mk θ hθ)⁻¹ :=
    (LineClass.mk_eq_mk_iff.2 ⟨e'⟩).trans (LineClass.inv_mk hθ).symm
  let m := SchemeTorsor.MapOver.ofPullback F (fst (projectiveLine k) P.base)
  have := isIso_comparison (fst (projectiveLine k) P.base).left (Over.w _) m.hom.left
    (congrArg CommaMorphism.left m.isPullback.w) (SchemeTorsor.schemeAct_comp_mapOver m) V
    F.isTorsorAction P.torsor.isTorsorAction
  have i : (Scheme.Modules.pullback f).obj (F.associatedBundle V) ≅ P.torsor.associatedBundle V :=
    @asIso _ _ _ _ _ this
  have hP : (P.torsor.associatedBundle V).IsInvertible := (hV.pullback f).of_iso i
  have h1 : LineClass.mk _ (hP.tensorObj (hθ.pullback f)) = 1 := by
    have h2 : LineClass.mk _ hP = LineClass.pullback f (LineClass.mk _ hV) :=
      (LineClass.mk_eq_mk_iff (hL := hV.pullback f).2 ⟨i⟩).symm
    refine (congrArg (· * LineClass.pullback f (LineClass.mk θ hθ)) h2).trans ?_
    rw [hc, ← map_mul, inv_mul_cancel, map_one]
  obtain ⟨t⟩ := LineClass.mk_eq_one_iff.1 h1
  obtain ⟨z, hz⟩ : ∃ z : Γ(Bun.twistedBundle V θ P,
      Limits.pullback.snd (projectiveLine k).hom P.base.hom ⁻¹ᵁ ⊤),
      Scheme.Modules.IsGenerator _ z := ⟨_, Scheme.Modules.isGenerator_of_iso_unit t⟩
  refine ⟨F, isAffineOpen_top (Spec (.of k)), ?_⟩
  rw [(Bun.isPerfectTwist_curve (C := projectiveLine k) hθ.isVectorBundle).perfectTwist_eq]
  refine ⟨⟨lineFrame z, fun W h => ?_⟩, rfl, rfl⟩
  rw [lineFrame_restrict]
  exact isQuasiIso_lineFrame_projectiveLine W.2 (hz.res _)

variable [CharZero k]

/-- For `GL₂` the restriction of `det_G` to `Bun_T` is the square of the determinant of cohomology
of the root line, twisted by a square root of the canonical bundle. -/
theorem nonempty_detRestriction_glTwo_iso {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom] {θ : C.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    Nonempty ((glTwo k).detRestriction C ≅
      (Bun.detCohomologyModule (FDComod.character k ((1, -1) : ℤ × ℤ)) θ).tensor
        (Bun.detCohomologyModule (FDComod.character k ((1, -1) : ℤ × ℤ)) θ)) := by
  obtain ⟨a⟩ := FurtherNotions.TwistedBundle.nonempty_character_iso_radicalComodule (k := k)
  obtain ⟨n⟩ := FurtherNotions.nonempty_normalisedDet_iso_of_iso (C := C) hθ.isVectorBundle a
  obtain ⟨d⟩ := FurtherNotions.NormalisedDet.nonempty_iso_detCohomologyModule (C := C)
    hθ.isVectorBundle (FDComod.character k ((1, -1) : ℤ × ℤ))
  obtain ⟨e⟩ := FurtherNotions.NormalisedDet.nonempty_dual_iso hθ (glTwo k).radicalComodule hω
  obtain ⟨t⟩ := FurtherNotions.NormalisedDet.nonempty_tensor_dual_iso hθ (glTwo k).radicalComodule
  obtain ⟨i⟩ := FurtherNotions.nonempty_normalisedDet_adjoint_restrict_iso (C := C) (glTwo k)
    (LanglandsSatake.isReductive_glTwo k) (Scheme.Modules.isInvertible_unit C.left).isVectorBundle
  let r := n.symm ≪≫ d
  exact ⟨i ≪≫ t ≪≫ StackModule.tensorIsoOfIso r (e ≪≫ r)⟩

/-- **The torus acts on the determinant line.** For `GL₂` on the projective line there are a torsor
`F` of the torus and a torsor of the Borel subgroup with two identifications of its torus torsor
with `F`, at which every isomorphism of `det_G` on `Bun_{N,F}` with a constant line differs. -/
theorem exists_app_ne :
    ∃ (F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k))
      (b : Bun (projectiveLine k) (glTwo k).borelGroup) (h h' : b.torsor.tot ⟶ F.tot)
      (hh : BorelTorus.InducesTorusTorsor (fst _ b.base) b.torsor F h)
      (hh' : BorelTorus.InducesTorusTorsor (fst _ b.base) b.torsor F h'),
      ∀ (M : (Spec (CommRingCat.of k)).Modules) [M.IsQuasicoherent]
        (e : (Bun.detAdjoint (G k) (projectiveLine k)).pullback
          (fixedTorusToGroup (glTwo k) (projectiveLine k) F) ≅ StackModule.const _ M),
        (e.hom.app ⟨b, h, hh⟩ : (Bun.detAdjoint (G k) (projectiveLine k)).obj
            ((borelToGroup (glTwo k) (projectiveLine k)).obj b) ⟶
          (Scheme.Modules.pullback b.base.hom).obj M) ≠ e.hom.app ⟨b, h', hh'⟩ := by
  have hG := LanglandsSatake.isReductive_glTwo k
  obtain ⟨θ, hθ, hω⟩ := projectiveLine.exists_squareRoot k
  obtain ⟨F, ha, r, h₀, h₁⟩ :=
    exists_resolution_rootLine (StatementNotions.isInvertible_of_rank_one hθ)
  obtain ⟨i⟩ := nonempty_detRestriction_glTwo_iso (C := projectiveLine k) hθ hω
  obtain ⟨j⟩ := FurtherNotions.nonempty_detAdjoint_bunInduced_iso hG (glTwo k) (projectiveLine k)
  let s : Multiplicative (ℤ × ℤ) →* k := (Units.coeHom k).comp
    ((zpowersHom kˣ (Units.mk0 2 two_ne_zero)).comp (AddMonoidHom.fst ℤ ℤ).toMultiplicative)
  let g : WithConv (AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] k) :=
    toConv (AddMonoidAlgebra.lift k k (ℤ × ℤ) s)
  have hg : IsCentral _ g := isCentral_of_isCommMonObj g
  have hV : pointOp (FDComod.character k ((1, -1) : ℤ × ℤ)) g = (2 : k) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have h : (FDComod.character k ((1, -1) : ℤ × ℤ)).coact v =
      v ⊗ₜ[k] AddMonoidAlgebra.single (1, -1) 1 := rfl
    simp [pointOp, h, g, s]
  have h₂ : (2 : k) * 2 ≠ 1 := by norm_num
  have : Subsingleton (Bun.ofTorsor F).base.left := inferInstanceAs (Subsingleton (Spec (.of k)))
  have : Nonempty (Bun.ofTorsor F).base.left := inferInstanceAs (Nonempty (Spec (.of k)))
  exact ⟨F, exists_app_ne_of_map_ne hG j i (τ := centralMap hg (Bun.ofTorsor F)) rfl fun h =>
    tensor_map_centralMap_ne hg hV two_ne_zero r h₀ h₁ h₂ (eq_of_heq h)⟩

end GLTwo

end ComplementaryLemmas

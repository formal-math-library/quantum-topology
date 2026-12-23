import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Canon.AlgebraicGeometry.Prestack.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.RingTheory.Ideal.Cotangent

universe v u₁ u₂ u

open CategoryTheory Limits Opposite MonoidalCategory
open scoped TensorProduct

namespace AlgebraicGeometry

variable {D : Type u₁} [Category.{v} D] {𝒜 : Type u₂} [Category.{v} 𝒜] (ι : Dᵒᵖ ⥤ 𝒜)

/-- The prestack `⸣Spec⸣(R)` of a possibly non-connective algebra `R`: `Maps(S, ⸢Spec⸣(R)) =
Hom_𝒜(R, ι S)` on test affines `S`; functorial in `R`, which gives (12.46) on `Hom(k[t], R)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §12.7.6, unnumbered.
Catalogue: rt-def-prestack-spec-associated-commutative-algebra. -/
def Prestack.spec : 𝒜ᵒᵖ ⥤ Dᵒᵖ ⥤ Type v :=
  coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj ι

/-- A commutative algebra `R ∈ ComAlg(QCoh(Y))`: for each affine `y : S → Y` an algebra
`Γ(S, y^*R)` under `ι S`, functorial over `Y`, with `Γ(S', y'^*R) = ι S' ⊗_{ι S} Γ(S, y^*R)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III: compatibility with
parabolic induction, §C.4.3, unnumbered.
Catalogue: rt-con-prestack-spec-relative-version. -/
structure Prestack.QCohAlgebra (Y : Dᵒᵖ ⥤ Type v) where
  /-- `(S, y) ↦ Γ(S, y^*R)`. -/
  obj : (CostructuredArrow CategoryTheory.yoneda Y)ᵒᵖ ⥤ 𝒜
  /-- The structure maps `O(S) → Γ(S, y^*R)`. -/
  unit : (CostructuredArrow.proj CategoryTheory.yoneda Y).op ⋙ ι ⟶ obj
  /-- Quasi-coherence: base change along `S' → S` over `Y` is a pushout. -/
  isPushout ⦃s t : (CostructuredArrow CategoryTheory.yoneda Y)ᵒᵖ⦄ (f : s ⟶ t) :
    IsPushout (unit.app s) (ι.map ((CostructuredArrow.proj CategoryTheory.yoneda Y).op.map f))
      (obj.map f) (unit.app t)

namespace Prestack.QCohAlgebra

variable {ι} {Y : Dᵒᵖ ⥤ Type v} (R : QCohAlgebra ι Y)

/-- The fibres of `⸣Spec_Y⸣(R)`: over `y : S → Y`, the maps `Γ(S, y^*R) → ι S` under `ι S`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III: compatibility with
parabolic induction, §C.4.3, unnumbered.
Catalogue: rt-con-prestack-spec-relative-version. -/
noncomputable def fibre : (CostructuredArrow CategoryTheory.yoneda Y)ᵒᵖ ⥤ Type v where
  obj s := {φ : R.obj.obj s ⟶ ι.obj ((CostructuredArrow.proj CategoryTheory.yoneda Y).op.obj s) //
    R.unit.app s ≫ φ = 𝟙 _}
  map f := TypeCat.ofHom fun φ => ⟨(R.isPushout f).desc (φ.1 ≫ ι.map _) (𝟙 _)
    (by rw [← Category.assoc, φ.2, Category.id_comp, Category.comp_id]), by
      simp only [Functor.comp_obj, Functor.op_obj, Functor.op_map, CostructuredArrow.proj_map,
        IsPushout.inr_desc]⟩
  map_id s := by
    ext φ; dsimp; apply (R.isPushout (𝟙 s)).hom_ext <;>
      simp only [CategoryTheory.Functor.map_id, CostructuredArrow.proj_map,
        CostructuredArrow.id_left, IsPushout.inl_desc, IsPushout.inr_desc, Category.id_comp,
        Functor.op_obj, Functor.comp_obj, φ.2]
    exact (congrArg (φ.1 ≫ ·) (ι.map_id _)).trans (Category.comp_id _)
  map_comp f g := by
    ext φ; dsimp; apply (R.isPushout (f ≫ g)).hom_ext <;>
      simp only [Functor.map_comp, Functor.op_obj, CostructuredArrow.proj_map,
        CostructuredArrow.comp_left, IsPushout.inl_desc, IsPushout.inr_desc, Category.assoc,
        IsPushout.inl_desc_assoc]
    exact congrArg (φ.1 ≫ ·) (ι.map_comp f.unop.left.op g.unop.left.op)

/-- `⸣Spec_Y⸣(R) ∈ PreStk_{/Y}`, with `S ×_Y ⸢Spec_Y⸣(R) = ⸢Spec⸣(Γ(S, y^*R))` for `S → Y`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III: compatibility with
parabolic induction, §C.4.3, unnumbered.
Catalogue: rt-con-prestack-spec-relative-version. -/
noncomputable def relativeSpec : Over Y :=
  (overEquivPresheafCostructuredArrow Y).inverse.obj R.fibre

end Prestack.QCohAlgebra

/-- The pro-algebra of functions `O_Y = ⸢lim⸣_i O_{Y_i}` of an ind-affine ind-scheme
`Y = colim_i Y_i`: the cofiltered diagram `i ↦ Γ(Y_i, O)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.7.6, unnumbered.
Catalogue: rt-con-pro-algebra-functions-o-y-ind-affine-ind-scheme. -/
def IndPresentation.proFunctions {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (P : IndPresentation Scheme.affinePoints Y) : P.Iᵒᵖ ⥤ CommRingCat.{u} :=
  P.X.op ⋙ Scheme.Γ

open Functor.LaxMonoidal
open scoped Obj

variable {C C' : Type*} [Category C] [Category C'] [MonoidalCategory C] [MonoidalCategory C']
  [BraidedCategory C] [BraidedCategory C'] (G : C' ⥤ C) [G.LaxBraided]

/-- `A = f_*(O_{Y'})`, a commutative algebra as `f_*` is right-lax symmetric monoidal.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.5, unnumbered.
Catalogue: rt-con-pushforward-algebra-f-factorization-f-through-modules. -/
def _root_.CategoryTheory.Functor.unitCommMon : CommMon C :=
  G.mapCommMon.obj (CommMon.trivial C')

/-- The comparison functor (3.6) `QCoh(Y') → A-mod(QCoh(Y))`, `F ↦ f_*F`; `f_*` factors by it.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.5, unnumbered.
Catalogue: rt-con-pushforward-algebra-f-factorization-f-through-modules. -/
def _root_.CategoryTheory.Functor.toModUnitCommMon :
    C' ⥤ CategoryTheory.Mod C G.unitCommMon.X where
  obj M := { X := G.obj M, mod := {
    smul := μ G (𝟙_ C') M ≫ G.map (λ_ M).hom
    one_smul := by
      change (ε G ≫ G.map (𝟙 _)) ▷ G.obj M ≫ μ G _ M ≫ G.map (λ_ M).hom = (λ_ (G.obj M)).hom
      rw [left_unitality]; simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    mul_smul := by
      change (μ G _ _ ≫ G.map (λ_ (𝟙_ C')).hom) ▷ G.obj M ≫ μ G _ M ≫ G.map (λ_ M).hom =
        (α_ _ _ _).hom ≫ G.obj (𝟙_ C') ◁ (μ G _ M ≫ G.map (λ_ M).hom) ≫ μ G _ M ≫
          G.map (λ_ M).hom
      have h : (λ_ (𝟙_ C')).hom ▷ M ≫ (λ_ M).hom =
        (α_ _ _ M).hom ≫ 𝟙_ C' ◁ (λ_ M).hom ≫ (λ_ M).hom := by monoidal
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        μ_natural_left_assoc, μ_natural_right_assoc]
      rw [← associativity_assoc]
      simp only [← Functor.map_comp, h] } }
  map {M N} f := Mod.Hom.mk' (G.map f) (by
    change (μ G _ M ≫ G.map (λ_ M).hom) ≫ G.map f = G.obj _ ◁ G.map f ≫ μ G _ N ≫ G.map _
    simp only [Category.assoc, μ_natural_right_assoc, ← Functor.map_comp, leftUnitor_naturality])
  map_id M := Mod.Hom.ext (G.map_id M)
  map_comp f g := Mod.Hom.ext (G.map_comp f g)

variable {I : Type u} [SmallCategory I] (A : Iᵒᵖ ⥤ CommRingCat.{u})

/-- `O(Y_i)^∨ ∈ QCoh^co(Y)`, the direct image of `O_{Y_i}` along `Y_i → Y`: `Γ(Y_i, O)` as a
`lim A`-module; for `L∇(Y)` with pieces `Spec Sym(M'_x)` this is `O(M'_x)^∨`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.10, unnumbered.
Catalogue: rt-con-structure-sheaf-pushforward-o-formal-loop-space. -/
noncomputable def directImageStructureSheaf (i : I) :
    ModuleCat.{u} (limit A : CommRingCat.{u}) :=
  (ModuleCat.restrictScalars (limit.π A (op i)).hom).obj (.of (A.obj (op i)) (A.obj (op i)))

/-- `Tot(W) = colim_i Spec Sym(W_i^∨)` for `W = colim_i W_i`: `Tot(W)(A) = W ⊗_k A`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §2.6.5,
unnumbered.
Catalogue: rt-con-tot-total-space-connective-complex-vector-spaces. -/
def totalSpace (k : Type u) [Field k] (W : Type u) [AddCommGroup W] [Module k W] :
    CommAlgCat.{u} k ⥤ Type u where
  obj B := W ⊗[k] B
  map f := TypeCat.ofHom (LinearMap.lTensor W f.hom.toLinearMap)
  map_id B := by
    ext x
    simp only [CommAlgCat.hom_id, AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearMap.id_coe,
      TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, id_eq, id_apply]
  map_comp f g := by
    ext x
    simp only [CommAlgCat.hom_comp, AlgHom.comp_toLinearMap, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, LinearMap.lTensor_comp_apply, comp_apply]

/-- `π : X → Q` is the étale quotient `X/G` of `X` by a natural action `act` of `G`: `Q` is an
étale sheaf, `π` is `G`-invariant, simply transitive on fibres, and étale-locally surjective.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III: compatibility with
parabolic induction, §4.4.3, unnumbered.
Catalogue: rt-con-identification-formal-completion-tale-quotient-l. -/
structure IsEtaleQuotient {X Q : AffineScheme.{u}ᵒᵖ ⥤ Type u} (G : AffineScheme.{u}ᵒᵖ ⥤ GrpCat.{u})
    (act : ∀ S, G.obj S → X.obj S → X.obj S) (π : X ⟶ Q) : Prop where
  /-- `act` is natural in `S`: `f^*(g · x) = f^*g · f^*x`. -/
  act_naturality ⦃S T : AffineScheme.{u}ᵒᵖ⦄ (f : S ⟶ T) (g : G.obj S) (x : X.obj S) :
    X.map f (act S g x) = act T (G.map f g) (X.map f x)
  /-- `1 · x = x`. -/
  one_act ⦃S⦄ (x : X.obj S) : act S 1 x = x
  /-- `(g h) · x = g · (h · x)`. -/
  mul_act ⦃S⦄ (g h : G.obj S) (x : X.obj S) : act S (g * h) x = act S g (act S h x)
  /-- `π(g · x) = π(x)`. -/
  map_act ⦃S⦄ (g : G.obj S) (x : X.obj S) : π.app S (act S g x) = π.app S x
  /-- `G(S)` acts simply transitively on the fibres of `X(S) → Q(S)`. -/
  existsUnique ⦃S⦄ (x y : X.obj S) : π.app S x = π.app S y → ∃! g : G.obj S, act S g x = y
  /-- `Q` is an étale sheaf: compatible sections on a jointly surjective étale family `T_j → S`
  of affines glue uniquely. -/
  isSheaf ⦃S : AffineScheme.{u}⦄ (J : Type u) (T : J → AffineScheme.{u}) (g : ∀ j, T j ⟶ S)
    (_ : ∀ j, Etale (AffineScheme.forgetToScheme.map (g j)))
    (_ : ∀ s : AffineScheme.forgetToScheme.obj S,
      ∃ j t, (AffineScheme.forgetToScheme.map (g j)).base t = s)
    (q : ∀ j, Q.obj (op (T j)))
    (_ : ∀ j j' (W : AffineScheme.{u}) (a : W ⟶ T j) (b : W ⟶ T j'), a ≫ g j = b ≫ g j' →
      Q.map a.op (q j) = Q.map b.op (q j')) :
    ∃! q₀ : Q.obj (op S), ∀ j, Q.map (g j).op q₀ = q j
  /-- Every `q ∈ Q(S)` lifts to `X` on a jointly surjective étale family `T_j → S`. -/
  locallySurjective ⦃S : AffineScheme.{u}⦄ (q : Q.obj (op S)) : ∃ (J : Type u)
    (T : J → AffineScheme.{u}) (g : ∀ j, T j ⟶ S),
    (∀ j, Etale (AffineScheme.forgetToScheme.map (g j))) ∧
    (∀ s : AffineScheme.forgetToScheme.obj S,
      ∃ j t, (AffineScheme.forgetToScheme.map (g j)).base t = s) ∧
    ∀ j, ∃ x, π.app _ x = Q.map (g j).op q

variable {k : Type u} [Field k] (B : Iᵒᵖ ⥤ CommAlgCat.{u} k)
  (x : B ⟶ (Functor.const _).obj (CommAlgCat.of k k))

/-- The pro-cotangent space `T*_y(Y) = ⸢lim⸣_i m_{y,i}/m_{y,i}^2` at a rational point
`y = (x_i) ∈ Y(k)` of `Y = ⸢colim⸣_i Spec B_i` (`x_i : B_i → k`, so `B_i/m_{y,i} = k`).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §E.6.6,
unnumbered.
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
def proCotangentSpace : Type u :=
  {ξ : ∀ i : I, (RingHom.ker (x.app (op i)).hom).Cotangent // ∀ ⦃i j : I⦄ (f : i ⟶ j),
    Ideal.mapCotangent _ _ (B.map f.op).hom (fun a ha => by
      rw [RingHom.mem_ker] at ha; rw [Ideal.mem_comap, RingHom.mem_ker]
      change (B.map f.op ≫ x.app (op i)).hom a = 0; rw [x.naturality]; exact ha) (ξ j) = ξ i}

/-- `SingSupp(F)` at `y`, for `F` supported on the piece `Z = Y_{i₀}`: the `ξ ∈ T*_y(Y)` with
`ξ_i ∈ SS_i`, the singular support of `F` on `Y_i`, for all pieces `Y_i ⊇ Z`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §E.6.6,
unnumbered.
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
def singularSupportFibre (i₀ : I)
    (SS : ∀ i : I, Set (RingHom.ker (x.app (op i)).hom).Cotangent) :
    Set (proCotangentSpace B x) :=
  {ξ | ∀ i, Nonempty (i₀ ⟶ i) → ξ.1 i ∈ SS i}

end AlgebraicGeometry

import Canon.AlgebraicGeometry.Shtuka.Lafforgue.LocalShtuka
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

universe w u
noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace CategoryTheory.ShriekSheafFormalism

variable (F : ShriekSheafFormalism.{w} (Type u)) [∀ X, MonoidalClosed (F.D X)]
  [∀ X, BraidedCategory (F.D X)] {Y : Type u} (A K : F.D Y)

set_option quotPrecheck false in set_option hygiene false in
/-- `pr₁ : Y × Y → Y`. -/
local notation "pr₁" => TypeCat.ofHom (_root_.Prod.fst : Y × Y → Y)
set_option quotPrecheck false in set_option hygiene false in
/-- `pr₂ : Y × Y → Y`. -/
local notation "pr₂" => TypeCat.ofHom (_root_.Prod.snd : Y × Y → Y)

set_option quotPrecheck false in set_option hygiene false in
/-- `DF ⊠ F = pr₁^* RHom(F, K_Y) ⊗ pr₂^* F` on `Y × Y`. -/
local notation "DF⊠F" => (F.pull pr₁).obj ((ihom A).obj K) ⊗ (F.pull pr₂).obj A

/-- `C♯_Δ`, from `(Spec k, E)` to `(Y × Y, DF ⊠ F)` on `Spec k ←π− Y −Δ→ Y × Y`: the tautological
`α♯ = curry' (𝟙 F) : π^*E = E_Y ⟶ RHom(F, F)`, then `kun : RHom(F, F) ≅ Δ^!(DF ⊠ F) = T`.
See more: lafforgue-v-chtoucas, §6.2, unnumbered, p. 76.
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
def coevDiagonal (T : F.D Y) (kun : (ihom A).obj A ≅ T) :
    (F.pull (TypeCat.ofHom fun _ : Y => PUnit.unit.{u + 1})).obj (𝟙_ (F.D PUnit.{u + 1})) ⟶ T :=
  (Functor.Monoidal.εIso _).inv ≫ curry' (𝟙 A) ≫ kun.hom

/-- `C_{Id×Frob}`, from `(Y × Y, DF ⊠ F)` to itself on `Y × Y ←Id×Frob− Y × Y −Id→ Y × Y`:
`(Id × Frob)^*(DF ⊠ F) ≅ DF ⊠ Frob^*F ⟶ DF ⊠ F` by `Id_{DF} ⊠ F_F`, for `φ = F_F`.
See more: lafforgue-v-chtoucas, §6.2, unnumbered, p. 76.
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
def frobeniusCorrespondence (frob : Y → Y) (φ : (F.pull (TypeCat.ofHom frob)).obj A ≅ A) :
    (F.pushShriek (𝟙 (Y × Y))).obj
      ((F.pull (TypeCat.ofHom fun y : Y × Y => (y.1, frob y.2))).obj (DF⊠F)) ⟶ DF⊠F :=
  (F.pushShriekId _).hom.app _ ≫ (Functor.Monoidal.μIso _ _ _).inv ≫
    ((F.pullComp _ pr₁).inv.app _ ⊗ₘ ((F.pullComp _ pr₂).inv.app A ≫
      (F.pullComp pr₂ (TypeCat.ofHom frob)).hom.app A ≫ (F.pull _).map φ.hom))

/-- `C♭_Δ`, from `(Y × Y, DF ⊠ F)` to `(Spec k, E)` on `Y × Y ←Δ− Y −π→ Spec k`: the tautological
`Δ^*(DF ⊠ F) ≅ DF ⊗ F ⟶ K_Y = π^!E`, the evaluation of `RHom(F, K_Y)` (`β ≫ ev`).
See more: lafforgue-v-chtoucas, §6.2, unnumbered, p. 76.
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
def evDiagonal : (F.pull (TypeCat.ofHom fun y : Y => (y, y))).obj (DF⊠F) ⟶ K :=
  (Functor.Monoidal.μIso _ _ _).inv ≫
    (((F.pullComp _ pr₁).inv.app _ ≫ (F.pullId Y).hom.app _) ⊗ₘ
      ((F.pullComp _ pr₂).inv.app A ≫ (F.pullId Y).hom.app A)) ≫
    (β_ _ _).hom ≫ (ihom.ev A).app K

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.Chtouca

/-- `Y♭ ⊆ Z^{({1},{2},I)}`, where `φ₂φ₁` extends to an isomorphism over `X × S`: the points whose
image under the local-model map `ε : Z → Gr^{({1},{2})}_{Δ(v)}` lies over the origin `o` of
`Gr^{({1,2})}_{Δ(v)} = Gr_v` under the convolution `π`. So it is `(π ∘ ε)⁻¹(o)`; `φ₁` and `φ₂`
themselves need not be isomorphisms. For `π = π^{({2},{1})}_{1,2}` it is `Y♯ ⊆ Z^{(I,{2},{1})}`.
See more: lafforgue-v-chtoucas, §6.3 b), pp. 78-79.
Catalogue: nt-con-cohomological-correspondence-c-realizing-the-restriction-of. -/
def convolutionFiberLocus {Z Gr₁₂ Gr : Type*} (ε : Z → Gr₁₂) (π : Gr₁₂ → Gr) (o : Gr) : Set Z :=
  {z | π (ε z) = o}

variable (F : ShriekSheafFormalism.{w} (Type u))

set_option quotPrecheck false in set_option hygiene false in
/-- `A ⊠ B = pr₁^*A ⊗ pr₂^*B` on `X × Y`. -/
local notation:70 A:71 " ⊠⟨" X ", " Y "⟩ " B:71 =>
  (F.pull (TypeCat.ofHom (Prod.fst : X × Y → X))).obj A ⊗
    (F.pull (TypeCat.ofHom (Prod.snd : X × Y → Y))).obj B

set_option quotPrecheck false in set_option hygiene false in
/-- `f^*`. -/
local notation "pull[" f "]" => F.pull (TypeCat.ofHom f)

set_option quotPrecheck false in set_option hygiene false in
/-- `f_!`. -/
local notation "push![" f "]" => F.pushShriek (TypeCat.ofHom f)

/-- `C♭`, from `(Z^{({1},{2},I)}, F)` to `(Z^{(I)} × v, F^{(I)} ⊠ E_v)` on
`Z ←i♭− Y♭ −p♭→ Z^{(I)} × v`: the inverse image of `C^{Gr}♭ ⊠ Id_{(K^{(I)}, S)}` along (6.12)
(vertical maps `q`, `q₀`), i.e. `φ`, then `bc` (base change and Künneth), then
`q₀^*(C^{Gr}♭ ⊠ S)`, then `ψ : q₀^*(E_v ⊠ S) ≅ F^{(I)} ⊠ E_v`.
See more: lafforgue-v-chtoucas, §6.3 b), pp. 78-79.
See more: lafforgue-v-chtoucas, §6.3 b), unnumbered, p. 81 (concluding sentence; construction begins
on preceding pages).
Catalogue: nt-con-cohomological-correspondence-c-realizing-the-restriction-of,
nt-con-cohomological-correspondence-c-realizing-restriction-of-the. -/
def flatCorrespondence {Z Z₀ Xv Gr₁₂ Gr Kc : Type u} (q : Z → Gr₁₂ × Kc) (π : Gr₁₂ → Gr) (o : Gr)
    (pFlat : convolutionFiberLocus (fun z => (q z).1) π o → Z₀ × Xv)
    (q₀ : Z₀ × Xv → PUnit.{u + 1} × Kc)
    (Fz : F.D Z) (F₀ : F.D Z₀) (IC : F.D Gr₁₂) (S : F.D Kc) (Ev : F.D PUnit.{u + 1})
    (cGr : push![fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj
      (pull[(Subtype.val : ↥(π ⁻¹' {o}) → Gr₁₂)].obj IC) ⟶ Ev)
    (φ : Fz ≅ pull[q].obj (IC ⊠⟨Gr₁₂, Kc⟩ S))
    (bc : push![pFlat].obj (pull[Subtype.val].obj (pull[q].obj (IC ⊠⟨Gr₁₂, Kc⟩ S))) ≅
      pull[q₀].obj (push![fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj
        (pull[(Subtype.val : ↥(π ⁻¹' {o}) → Gr₁₂)].obj IC) ⊠⟨PUnit.{u + 1}, Kc⟩ S))
    (ψ : pull[q₀].obj (Ev ⊠⟨PUnit.{u + 1}, Kc⟩ S) ≅ F₀ ⊠⟨Z₀, Xv⟩ 𝟙_ (F.D Xv)) :
    push![pFlat].obj (pull[Subtype.val].obj Fz) ⟶ F₀ ⊠⟨Z₀, Xv⟩ 𝟙_ (F.D Xv) :=
  (F.pushShriek _).map ((F.pull _).map φ.hom) ≫ bc.hom ≫
    (F.pull _).map ((F.pull _).map cGr ▷ _) ≫ ψ.hom

/-- `C_F`, from `(Z^{(I,{2},{1})}, F')` to `(Z^{({1},{2},I)}, F)`: the inverse-image
correspondence on `Z' ←Fr₁^{deg v}− Z = Z` (`fr`, the composite of (6.13)), given by
`F₁^{deg v} : (Fr₁^{deg v})^*F' ≅ F` (`φ`, the iterate of the isomorphism of Proposition 3.3).
See more: lafforgue-v-chtoucas, §6.3 c), unnumbered, pp. 81-82.
Catalogue: nt-con-construction-of-the-cohomological-correspondence-c-f-realizi. -/
def frobeniusPowerCorrespondence {Z Z' : Type u} (fr : Z → Z') (K' : F.D Z') (K : F.D Z)
    (φ : pull[fr].obj K' ≅ K) : (F.pushShriek (𝟙 Z)).obj (pull[fr].obj K') ⟶ K :=
  (F.pushShriekId Z).hom.app _ ≫ φ.hom

/-- `C♯`, from `(Z^{(I)} × v, F^{(I)} ⊠ E_v)` to `(Z^{(I,{2},{1})}, F)` on
`Z^{(I)} × v ←p♯− Y♯ −i♯→ Z`, with `Y♯` the `convolutionFiberLocus` of `π = π^{({2},{1})}_{1,2}`.
It is the inverse image along (6.17) of `C^{Gr}♯ ⊠ Id_{(K^{(I)}, S)}`: `ψ`, then `bc` (base change
and Künneth), then `q^*(C^{Gr}♯ ⊠ S)`, then `φ : q^*(IC ⊠ S) ≅ F`.
See more: lafforgue-v-chtoucas, §6.3 d), unnumbered, pp. 82-83.
Catalogue: nt-con-construction-of-the-cohomological-correspondence-c-realizing. -/
def sharpCorrespondence {Z Z₀ Xv Gr₂₁ Gr Kc : Type u} (q : Z → Gr₂₁ × Kc) (π : Gr₂₁ → Gr) (o : Gr)
    (pSharp : convolutionFiberLocus (fun z => (q z).1) π o → Z₀ × Xv)
    (q₀ : Z₀ × Xv → PUnit.{u + 1} × Kc)
    (Fz : F.D Z) (F₀ : F.D Z₀) (IC : F.D Gr₂₁) (S : F.D Kc) (Ev : F.D PUnit.{u + 1})
    (cGr : push![(Subtype.val : ↥(π ⁻¹' {o}) → Gr₂₁)].obj
      (pull[fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj Ev) ⟶ IC)
    (ψ : F₀ ⊠⟨Z₀, Xv⟩ 𝟙_ (F.D Xv) ≅ pull[q₀].obj (Ev ⊠⟨PUnit.{u + 1}, Kc⟩ S))
    (bc : push![(Subtype.val : convolutionFiberLocus (fun z => (q z).1) π o → Z)].obj
        (pull[pSharp].obj (pull[q₀].obj (Ev ⊠⟨PUnit.{u + 1}, Kc⟩ S))) ≅
      pull[q].obj (push![(Subtype.val : ↥(π ⁻¹' {o}) → Gr₂₁)].obj
        (pull[fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj Ev) ⊠⟨Gr₂₁, Kc⟩ S))
    (φ : pull[q].obj (IC ⊠⟨Gr₂₁, Kc⟩ S) ≅ Fz) :
    push![(Subtype.val : convolutionFiberLocus (fun z => (q z).1) π o → Z)].obj
      (pull[pSharp].obj (F₀ ⊠⟨Z₀, Xv⟩ 𝟙_ (F.D Xv))) ⟶ Fz :=
  (F.pushShriek _).map ((F.pull _).map ψ.hom) ≫ bc.hom ≫
    (F.pull _).map ((F.pull _).map cGr ▷ _) ≫ φ.hom

variable {E LG : Type u} [Field E] [Group LG]

/-- `C^{Gr}♯`, from `(v, E_v)` to `(Gr^{({2},{1})}_{Δ(v)}, IC)` on `v ←p♯− Y♯ −i♯→ Gr^{({2},{1})}`,
with `Y♯ = π⁻¹(o)` for `π = π^{({2},{1})}_{1,2}` ((6.16)). It is the morphism
`i♯_! p♯^*E_v ≅ π^*ν_!E_v` (`bc⁻¹`), then `π^*` of `ν_!E_v ≅ S(𝟙) ⟶ S(V ⊗ V*) ≅ π_! IC` (by
`S(δ_V)`, `unit` and `fusion`), then the counit `π^*π_! IC ⟶ IC` (`π` proper).
See more: lafforgue-v-chtoucas, §6.3 d), unnumbered, p. 83.
Catalogue: nt-con-cohomological-correspondence-c-gr-associated-to-the-coevalua. -/
def localModelCoevCorrespondence {Gr₂₁ Gr : Type u} (S : FDRep E LG ⥤ F.D Gr) (π : Gr₂₁ → Gr)
    (o : Gr) (IC : F.D Gr₂₁) (V Vd : FDRep E LG) [ExactPairing V Vd] (Ev : F.D PUnit.{u + 1})
    (fusion : push![π].obj IC ≅ S.obj (V ⊗ Vd))
    (unit : S.obj (𝟙_ _) ≅ push![fun _ : PUnit.{u + 1} => o].obj Ev)
    (bc : pull[π].obj (push![fun _ : PUnit.{u + 1} => o].obj Ev) ≅
      push![(Subtype.val : ↥(π ⁻¹' {o}) → Gr₂₁)].obj
        (pull[fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj Ev))
    (counit : pull[π].obj (push![π].obj IC) ⟶ IC) :
    push![(Subtype.val : ↥(π ⁻¹' {o}) → Gr₂₁)].obj
      (pull[fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj Ev) ⟶ IC :=
  bc.inv ≫ (F.pull _).map (unit.inv ≫ S.map (η_ V Vd) ≫ fusion.inv) ≫ counit

set_option quotPrecheck false in
/-- `W ⊠ U`, a representation of `G₁ × G₂`. -/
local notation:70 W:71 " ⊠ᵣ " U:71 => ((Action.res (FGModuleCat _) (MonoidHom.fst _ _)).obj W ⊗
  (Action.res (FGModuleCat _) (MonoidHom.snd _ _)).obj U)

/-- `C_n(U) : H_{N,I∪{0},W⊠V} ⟶ H^{≤µ+n·deg(v)·κ}_{N,I∪{0},W⊠V}` on `(X ∖ N)^I × v`, in the
diagonal encoding: `Γ = Ĝ` and `Vn = V^{⊗{0,…,n}} = V^{⊗(n+1)}` with the diagonal `Ĝ`-action (the
legs `{0,…,n}` coalesced on `Δ(v)`), so `U : Vn ⟶ Vn` ranges over `End_Ĝ(V^{⊗(n+1)})`, which
contains the permutations of `{0,…,n}` and the antisymmetriser `A_{{0,…,n}}`; `Vd = (V*)^{⊠n}`.
It is `creation` (`n` times `C♯_{δ_V}`), then `H(Id_W ⊠ U ⊠ Id_{(V*)^{⊠n}})`, then
`frob = Π_{j=1}^n F_j^{deg v}`, then `annihilation` (`n` times `C♭_{ev_V}`).
See more: lafforgue-v-chtoucas, equation (7.6), p. 104.
Catalogue: nt-con-the-morphism-c-n-u-on-cohomology-sheaves-of-chtoucas-via-cre. -/
def creationFrobeniusAnnihilation {B Γ₀ Γ Γ' : Type u} [Group Γ₀] [Group Γ] [Group Γ']
    (H H' : FDRep E (Γ₀ × (Γ × Γ')) ⥤ F.D B) {A A' : F.D B} (W : FDRep E Γ₀) (Vn : FDRep E Γ)
    (Vd : FDRep E Γ') (U : Vn ⟶ Vn) (creation : A ⟶ H.obj (W ⊠ᵣ (Vn ⊠ᵣ Vd)))
    (frob : H.obj (W ⊠ᵣ (Vn ⊠ᵣ Vd)) ⟶ H'.obj (W ⊠ᵣ (Vn ⊠ᵣ Vd)))
    (annihilation : H'.obj (W ⊠ᵣ (Vn ⊠ᵣ Vd)) ⟶ A') : A ⟶ A' :=
  creation ≫ H.map ((Action.res (FGModuleCat E) (MonoidHom.fst Γ₀ (Γ × Γ'))).obj W ◁
    (Action.res (FGModuleCat E) (MonoidHom.snd Γ₀ (Γ × Γ'))).map
      ((Action.res (FGModuleCat E) (MonoidHom.fst Γ Γ')).map U ▷ _)) ≫ frob ≫ annihilation

end AlgebraicGeometry.Chtouca

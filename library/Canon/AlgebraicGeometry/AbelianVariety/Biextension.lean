import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Canon.AlgebraicGeometry.Group.Torsor
import Canon.AlgebraicGeometry.AbelianVariety.Dual
import Mathlib.CategoryTheory.Sites.CartesianMonoidal

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- `π : W ⟶ Y` with a right `G`-action is a `G_Y`-torsor: the action preserves `π`, the shear
`W ⊗ G ⟶ W ×_Y W` is bijective on `T`-points, and `π` is a covering for `cover`.
See more: milne-adt, §C (Appendix C), p.316 (pdf p.324), prose, 'Biextensions'.
Catalogue: nt-def-biextension. -/
structure IsTorsorOver (cover : MorphismProperty C) (G : C) [GrpObj G] {W Y : C}
    [RightActObj G W] (π : W ⟶ Y) : Prop where
  /-- `π (w g) = π w`. -/ act_comp : RightActObj.act (M := G) ≫ π = fst W G ≫ π
  /-- `v = u g` for a unique `g` when `π u = π v`. -/
  existsUnique {T : C} (u v : T ⟶ W) :
    u ≫ π = v ≫ π → ∃! g : T ⟶ G, lift u g ≫ RightActObj.act = v
  /-- `π` is a covering. -/ isCover : cover π

/-- A partial law on `W` over `p : W ⟶ P`, along `q : W ⟶ Q`: `w + w'` for `T`-points with
`p w = p w'`, natural in `T`, a commutative group law on each fibre of `p` with zero section
`e : P ⟶ W` over `0 ∈ Q`, `q` additive, and `w g + w' g' = (w + w') (g g')`. For `p = pr_B π`
this is Milne's `(m_B, e_B)` with (i).
See more: milne-adt, §C (Appendix C), p.316 (pdf p.324), prose, 'Biextensions'.
Catalogue: nt-def-biextension. -/
structure Biextension.PartialLaw (G : C) {P Q W : C} [GrpObj Q] [GrpObj G] [RightActObj G W]
    (p : W ⟶ P) (q : W ⟶ Q) where
  /-- `w + w'`. -/ add {T : C} (w w' : T ⟶ W) : w ≫ p = w' ≫ p → (T ⟶ W)
  /-- Naturality in `T`. -/
  comp_add {T T' : C} (f : T' ⟶ T) (w w' : T ⟶ W) (h h') :
    f ≫ add w w' h = add (f ≫ w) (f ≫ w') h'
  /-- The zero section `e`. -/ zero : P ⟶ W
  /-- `p ∘ e = 1`. -/ zero_p : zero ≫ p = 𝟙 P
  /-- `q ∘ e = 0`. -/ zero_q : zero ≫ q = 1
  /-- `p (w + w') = p w`. -/ add_p {T : C} (w w' : T ⟶ W) (h) : add w w' h ≫ p = w ≫ p
  /-- `q (w + w') = q w + q w'`. -/
  add_q {T : C} (w w' : T ⟶ W) (h) : add w w' h ≫ q = (w ≫ q) * (w' ≫ q)
  /-- Commutativity. -/ add_comm {T : C} (w w' : T ⟶ W) (h) : add w w' h = add w' w h.symm
  /-- Associativity. -/
  add_assoc {T : C} (w w' w'' : T ⟶ W) (h₁ h₂ h₃ h₄) :
    add (add w w' h₁) w'' h₂ = add w (add w' w'' h₃) h₄
  /-- `e(p w) + w = w`. -/ zero_add {T : C} (w : T ⟶ W) (h) : add (w ≫ p ≫ zero) w h = w
  /-- Inverses. -/ exists_add_eq_zero {T : C} (w : T ⟶ W) : ∃ w' h, add w w' h = w ≫ p ≫ zero
  /-- `w g + w' g' = (w + w') (g g')`. -/
  act_add {T : C} (w w' : T ⟶ W) (g g' : T ⟶ G) (h h') :
    add (lift w g ≫ RightActObj.act) (lift w' g' ≫ RightActObj.act) h' =
      lift (add w w' h) (g * g') ≫ RightActObj.act

/-- A biextension of `(B, A)` by `G` (Grothendieck): `π : W ⟶ B × A`, a `G_{B×A}`-torsor, with
partial laws `+_B` (over `B`, extending `A_B` by `G_B`) and `+_A` (over `A`) satisfying (iii):
`(w₁₁ +_B w₁₂) +_A (w₂₁ +_B w₂₂) = (w₁₁ +_A w₂₁) +_B (w₁₂ +_A w₂₂)`.
See more: milne-adt, §C (Appendix C), p.316 (pdf p.324), prose, 'Biextensions'.
Catalogue: nt-def-biextension. -/
structure Biextension (cover : MorphismProperty C) (B A G : C) [GrpObj B] [IsCommMonObj B]
    [GrpObj A] [IsCommMonObj A] [GrpObj G] [IsCommMonObj G] where
  /-- The total space. -/ W : C
  /-- `π : W ⟶ B × A`. -/ π : W ⟶ B ⊗ A
  /-- The action of `G`. -/ [rightAct : RightActObj G W]
  /-- (a) `W` is a `G_{B×A}`-torsor. -/ isTorsor : IsTorsorOver cover G π
  /-- (b), (i): `+_B`, `e_B`. -/ lawB : Biextension.PartialLaw G (π ≫ fst B A) (π ≫ snd B A)
  /-- (c), (ii): `+_A`, `e_A`. -/ lawA : Biextension.PartialLaw G (π ≫ snd B A) (π ≫ fst B A)
  /-- (iii): the two ways of adding four points agree. -/
  add_add {T : C} (w₁₁ w₁₂ w₂₁ w₂₂ : T ⟶ W) (h₁ h₂ h₃ h₄ h₅ h₆) :
    lawA.add (lawB.add w₁₁ w₁₂ h₁) (lawB.add w₂₁ w₂₂ h₂) h₃ =
      lawB.add (lawA.add w₁₁ w₂₁ h₄) (lawA.add w₁₂ w₂₂ h₅) h₆

attribute [instance] Biextension.rightAct

variable {cover : MorphismProperty C} {B A G : C} [GrpObj B] [IsCommMonObj B] [GrpObj A]
  [IsCommMonObj A] [GrpObj G] [IsCommMonObj G]

variable (cover B A G) in
/-- `Biext(B, A; G)`: biextensions up to isomorphisms `W ≅ W'` over `B × A` that are
`G`-equivariant and additive for `+_B` and `+_A`. For schemes over `X` and
`Scheme.flatCover X` it is `Biext_X(B, A; G)`; for sheaves on `X_fl` and the epimorphisms,
`Biext_{X_fl}(B, A; G)` (with the cartesian monoidal structure and braiding as local instances).
See more: milne-adt, p.317 (pdf p.325), prose, after Example C.1.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
def Biext : Type (max u v) :=
  Quot fun E F : Biextension cover B A G => ∃ e : E.W ≅ F.W, e.hom ≫ F.π = E.π ∧
    (∀ {T : C} (w : T ⟶ E.W) (g : T ⟶ G),
      (lift w g ≫ RightActObj.act) ≫ e.hom = lift (w ≫ e.hom) g ≫ RightActObj.act) ∧
    (∀ {T : C} (w w' : T ⟶ E.W) (h h'),
      E.lawB.add w w' h ≫ e.hom = F.lawB.add (w ≫ e.hom) (w' ≫ e.hom) h') ∧
    ∀ {T : C} (w w' : T ⟶ E.W) (h h'),
      E.lawA.add w w' h ≫ e.hom = F.lawA.add (w ≫ e.hom) (w' ≫ e.hom) h'

namespace Biextension

/-- `v − u ∈ G(T)` for points `u, v` of `W` over the same point of `B × A`: the `g` with `u g = v`.
See more: milne-adt, p.319 (pdf p.327), prose, before Corollary C.5.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
noncomputable def diff (E : Biextension cover B A G) {T : C} (u v : T ⟶ E.W)
    (h : u ≫ E.π = v ≫ E.π) : T ⟶ G :=
  (E.isTorsor.existsUnique u v h).exists.choose

/-- `n w = w + ⋯ + w` for a partial law (`0 w = e(p w)`), with `p (n w) = p w`, `q (n w) = n q(w)`.
See more: milne-adt, p.319 (pdf p.327), prose, before Corollary C.5.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
def PartialLaw.nsmul {P Q W : C} [GrpObj Q] [RightActObj G W] {p : W ⟶ P} {q : W ⟶ Q}
    (L : PartialLaw G p q) {T : C} (w : T ⟶ W) :
    (n : ℕ) → {s : T ⟶ W // s ≫ p = w ≫ p ∧ s ≫ q = (w ≫ q) ^ n}
  | 0 => ⟨w ≫ p ≫ L.zero, by simp only [Category.assoc, L.zero_p, Category.comp_id],
      by simp only [Category.assoc, L.zero_q, MonObj.comp_one, pow_zero]⟩
  | n + 1 => ⟨L.add (L.nsmul w n).1 w (L.nsmul w n).2.1,
      by rw [L.add_p, (L.nsmul w n).2.1], by rw [L.add_q, (L.nsmul w n).2.2, pow_succ]⟩

/-- The pairing `e_n(b, a) ∈ G(T)`, `b ∈ B_n(T)`, `a ∈ A_n(T)`, at a point `w` of `W` over `(b, a)`:
`n w` for `+_B` lies over `(b, 0)` and is `e_B(b) g`; for `+_A` it is `e_A(a) g'`; `e_n = g g'⁻¹`.
See more: milne-adt, p.319 (pdf p.327), prose, before Corollary C.5.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
noncomputable def torsionPairing (E : Biextension cover B A G) (n : ℕ) {T : C} (w : T ⟶ E.W)
    (hb : (w ≫ E.π ≫ fst B A) ^ n = 1) (ha : (w ≫ E.π ≫ snd B A) ^ n = 1) : T ⟶ G :=
  E.diff (w ≫ (E.π ≫ fst B A) ≫ E.lawB.zero) (E.lawB.nsmul w n).1 (hom_ext _ _
      (by simp only [Category.assoc, E.lawB.zero_p, Category.comp_id, (E.lawB.nsmul w n).2.1])
      (by simp only [Category.assoc, E.lawB.zero_q, MonObj.comp_one, (E.lawB.nsmul w n).2.2,
        ha])) *
    (E.diff (w ≫ (E.π ≫ snd B A) ≫ E.lawA.zero) (E.lawA.nsmul w n).1 (hom_ext _ _
      (by simp only [Category.assoc, E.lawA.zero_q, MonObj.comp_one, (E.lawA.nsmul w n).2.2, hb])
      (by simp only [Category.assoc, E.lawA.zero_p, Category.comp_id,
        (E.lawA.nsmul w n).2.1])))⁻¹

end Biextension

end CategoryTheory

namespace CategoryTheory.Biextension.PartialLaw

open AlgebraicGeometry

variable {K : Type u} [Field K] {P Q G W : Over (Spec (.of K))} [GrpObj Q] [IsCommMonObj Q]
  [GrpObj G] [IsCommMonObj G] [RightActObj G W] {p : W ⟶ P} {q : W ⟶ Q}

/-- The restriction `W(t) = W ×_P {t}` of a partial law along a `K`-point `t` of `P`: an extension
`0 → G → W(t) → Q → 0` with `W(t) ⟶ W` a pullback of `t`, `q` the projection, the kernel
point `g` sent to `e(t) g`, and `W(t) ⟶ W` additive.
See more: milne-adt, p.318 (pdf p.326), prose, before Proposition C.3.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
structure Restriction (L : PartialLaw G p q) (t : 𝟙_ _ ⟶ P) where
  /-- The extension `W(t)`. -/ ext : GroupScheme.Extension Q G
  /-- `W(t) ⟶ W`. -/ emb : ext.obj ⟶ W
  /-- `W(t) = W ×_P {t}`. -/ isPullback : IsPullback emb (toUnit ext.obj) p t
  /-- `q` is the projection. -/ comp_q : emb ≫ q = ext.proj
  /-- The kernel point `g` is `e(t) g`. -/
  incl_comp : ext.incl ≫ emb = lift (toUnit G ≫ t ≫ L.zero) (𝟙 G) ≫ RightActObj.act
  /-- Additivity. -/
  mul_comp {T : Over (Spec (.of K))} (x y : T ⟶ ext.obj) (h) :
    (x * y) ≫ emb = L.add (x ≫ emb) (y ≫ emb) h

/-- `t ↦ [W(t)] : P(K) → Ext¹_K(Q, G)`: for `+_B` the map `B → Ext¹(A, G)`, for `+_A` the map
`A → Ext¹(B, G)`.
See more: milne-adt, p.318 (pdf p.326), prose, before Proposition C.3.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
def extClass (L : PartialLaw G p q) (R : ∀ t, L.Restriction t) (t : 𝟙_ _ ⟶ P) :
    GroupScheme.ExtOne Q G :=
  Quot.mk _ (R t).ext

end CategoryTheory.Biextension.PartialLaw

namespace AlgebraicGeometry

/-- The coverings of the flat topology on schemes over `X`: `f` with `{f}` generating an fppf
covering sieve of its target.
See more: milne-adt, p.317 (pdf p.325), prose, after Example C.1.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
def Scheme.flatCover (X : Scheme.{u}) : MorphismProperty (Over X) :=
  fun _ _ f => Sieve.generate (Presieve.singleton f.left) ∈ fppfTopology _

/-- Multiplication by a global section `r ∈ Γ(T, 𝒪_T)`: the endomorphism of `𝒪_T` sending `1` to
`r`. `G_m` acts on the frames of a Poincaré biextension through it.
See more: milne-adt, Example C.1, p.317 (pdf p.325).
Catalogue: nt-con-poincar-biextension. -/
noncomputable def Scheme.Modules.mulBy {T : Scheme.{u}} (r : Γ(T, ⊤)) :
    SheafOfModules.unit T.ringCatSheaf ⟶ SheafOfModules.unit T.ringCatSheaf :=
  (SheafOfModules.unitHomEquiv _).symm
    { val := fun _ => T.presheaf.map (homOfLE le_top).op r
      property := fun f => by
        change T.presheaf.map f (T.presheaf.map _ r) = _
        rw [← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl }

/-- `μ_0(T) = 𝔾_m(T) ≃ Γ(T, 𝒪_T)ˣ`: a `T`-point of `μ_0 = Spec Γ(S)[ℤ] ×_{Spec Γ(S)} S` is a ring
map `Γ(S)[ℤ] → Γ(T, 𝒪_T)` over `Γ(S)`, i.e. a monoid map `ℤ → Γ(T, 𝒪_T)`, i.e. the unit it sends
the generator to.
See more: milne-adt, Example C.1, p.317 (pdf p.325).
Catalogue: nt-con-poincar-biextension. -/
noncomputable def GroupScheme.muZeroEquiv {S : Scheme.{u}} (T : Over S) :
    (T ⟶ (GroupScheme.mu S 0).X) ≃ Γ(T.left, ⊤)ˣ :=
  (GroupScheme.baseChangeHomEquiv (CommRingCat.ofHom (algebraMap Γ(S, ⊤)
    (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod 0))))) T).trans <|
  ({ toFun := fun f => f.1.hom.toMonoidHom.comp (MonoidAlgebra.of Γ(S, ⊤) _)
     invFun := fun g => ⟨CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom T.hom.appTop.hom g
        fun _ _ => Commute.all _ _), by
          ext r
          simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.liftNCRingHom_single]⟩
     left_inv := fun f => by
        apply Subtype.ext
        apply CommRingCat.hom_ext
        apply MonoidAlgebra.ringHom_ext
        · intro r
          have h := congrArg (fun q => q.hom r) f.2
          simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
            CommRingCat.hom_ofHom] at h
          simp only [CommRingCat.hom_ofHom, MonoidAlgebra.liftNCRingHom_single, map_one]
          rw [← h, _root_.mul_one]
          simp [MonoidAlgebra.coe_algebraMap]
        · intro m
          simp only [CommRingCat.hom_ofHom, MonoidAlgebra.liftNCRingHom_single, map_one,
            _root_.one_mul]
          rfl
     right_inv := fun g => MonoidHom.ext fun m => by
        simp [MonoidAlgebra.liftNCRingHom_single] } :
      {f : CommRingCat.of (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod 0))) ⟶ Γ(T.left, ⊤) //
        CommRingCat.ofHom (algebraMap Γ(S, ⊤) (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod 0)))) ≫
          f = T.hom.appTop} ≃ (Multiplicative (ZMod 0) →* Γ(T.left, ⊤))).trans
  (MonoidHom.toHomUnitsMulEquiv.toEquiv.trans (zpowersHom Γ(T.left, ⊤)ˣ).symm :
    (Multiplicative ℤ →* Γ(T.left, ⊤)) ≃ Γ(T.left, ⊤)ˣ)

variable {K : Type u} [Field K] (B A : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
  [IsAbelianVariety B] [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A]
  [EnoughInjectives (SheafOfModules.{u} (B ⊗ A).left.ringCatSheaf)]

/-- A Poincaré sheaf on `B × A`: an invertible sheaf whose restrictions to `{0} × A` and
`B × {0}` are trivial, with `χ(B × A, P) = ±1`.
See more: milne-adt, Example C.1, p.317 (pdf p.325).
Catalogue: nt-def-poincar-bundle. -/
def Scheme.Modules.IsPoincare (P : (B ⊗ A).left.Modules) : Prop :=
  P.IsInvertible ∧
    Nonempty ((Scheme.Modules.pullback (lift (toUnit A ≫ η[B]) (𝟙 A)).left).obj P ≅
      SheafOfModules.unit A.left.ringCatSheaf) ∧
    Nonempty ((Scheme.Modules.pullback (lift (𝟙 B) (toUnit B ≫ η[A])).left).obj P ≅
      SheafOfModules.unit B.left.ringCatSheaf) ∧
    (Scheme.Modules.eulerChar (B ⊗ A) P = 1 ∨ Scheme.Modules.eulerChar (B ⊗ A) P = -1)

/-- The Poincaré biextension of a Poincaré sheaf `P`: a biextension of `(B, A)` by `G_m` (flat
topology) that is `W = Isom(𝒪, P)`: a point `w` over `t : T ⟶ B × A` is `ψ_w : 𝒪_T ≅ t^*P`, i.e.
the nowhere-vanishing section `s_w = ψ_w(1)` of `t^*P`, recorded by its frame
`ψ_w⁻¹ : t^*P ≅ 𝒪_T`, naturally in `T`; `g ∈ G_m(T)` acts by scalars, `s_{w g} = g · s_w`.
See more: milne-adt, Example C.1, p.317 (pdf p.325).
Catalogue: nt-con-poincar-biextension. -/
structure PoincareBiextension (P : (B ⊗ A).left.Modules) where
  /-- `P` is a Poincaré sheaf. -/ isPoincare : Scheme.Modules.IsPoincare B A P
  /-- The biextension. -/
  biext : Biextension (Scheme.flatCover _) B A (GroupScheme.mu (Spec (.of K)) 0).X
  /-- Points `w` over `t` are the trivialisations of `t^*P`, by `w ↦ ψ_w⁻¹`. -/
  frame {T : Over (Spec (.of K))} (t : T ⟶ B ⊗ A) : {w : T ⟶ biext.W // w ≫ biext.π = t} ≃
    ((Scheme.Modules.pullback t.left).obj P ≅ SheafOfModules.unit T.left.ringCatSheaf)
  /-- The frame `ψ_{h ≫ w}⁻¹` of `h ≫ w` is the pullback of the frame `ψ_w⁻¹` of `w`. -/
  frame_comp {T T' : Over (Spec (.of K))} (h : T' ⟶ T) (t : T ⟶ B ⊗ A)
    (w : {w : T ⟶ biext.W // w ≫ biext.π = t}) :
    (frame (h ≫ t) ⟨h ≫ w.1, by rw [Category.assoc, w.2]⟩).hom =
      (Scheme.Modules.pullbackComp h.left t.left).inv.app P ≫
        (Scheme.Modules.pullback h.left).map (frame t w).hom ≫
          (Scheme.Modules.pullbackUnitIso h.left).hom
  /-- `g` acts by scalars on `Isom(𝒪, P)`: `ψ_{w g} = ψ_w ∘ (· g)`, i.e. `s_{w g} = g · s_w` (the
  opposite sign, `ψ_{w g} = ψ_w ∘ (· g⁻¹)`, is the Poincaré biextension of `P⁻¹`). -/
  frame_act {T : Over (Spec (.of K))} (t : T ⟶ B ⊗ A)
    (w v : {w : T ⟶ biext.W // w ≫ biext.π = t}) (g : T ⟶ (GroupScheme.mu (Spec (.of K)) 0).X) :
    v.1 = lift w.1 g ≫ RightActObj.act →
      (frame t v).inv ≫ (frame t w).hom =
        Scheme.Modules.mulBy (GroupScheme.muZeroEquiv T g : Γ(T.left, ⊤))

end AlgebraicGeometry

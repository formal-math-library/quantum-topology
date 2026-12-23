import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer
import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- The diagonal action `(g, (l, v)) ↦ (g l, g v)` of `𝒢` on `L ×_X V`.
See more: ngo-lemme-fondamental, §4, opening notations, unnumbered.
Catalogue: nt-con-twists-g-d-t-d-c-d-of-g-t-c-by-the-gm-torsor-of-d. -/
def diagonalSMul (L V : Over X) [ModObj 𝒢 L] [ModObj 𝒢 V] : 𝒢 ⊗ (L ⊗ V) ⟶ L ⊗ V :=
  lift (lift (fst _ _) (snd _ _ ≫ fst L V) ≫ ModObj.smul (M := 𝒢))
    (lift (fst _ _) (snd _ _ ≫ snd L V) ≫ ModObj.smul (M := 𝒢))

/-- The twist `V_L = L ×^𝒢 V` of an `X`-scheme `V` with a `𝒢`-action by a `𝒢`-torsor `L` over `X`
(Ngô: `𝔤_D, 𝔱_D, 𝔠_D`, `𝒢 = 𝔾_m` by homotheties): `q : L ×_X V → V_L`, `q(g l, g v) = q(l, v)`,
with `(l, v) ↦ (l, q(l, v))` an isomorphism `L ×_X V ≅ L ×_X V_L`.
See more: ngo-lemme-fondamental, §4, opening notations, unnumbered.
Catalogue: nt-con-twists-g-d-t-d-c-d-of-g-t-c-by-the-gm-torsor-of-d. -/
structure Scheme.Torsor.Twist (L : Scheme.Torsor 𝒢 (Over.mk (𝟙 X))) (V : Over X) [ModObj 𝒢 V] where
  /-- The twisted scheme `V_L`. -/ tot : Over X
  /-- The quotient map `(l, v) ↦ [l, v]`. -/ quot : L.tot ⊗ V ⟶ tot
  quot_smul : diagonalSMul 𝒢 L.tot V ≫ quot = snd 𝒢 _ ≫ quot
  isIso_descent : IsIso (lift (fst L.tot V) quot)

/-- The Hitchin moduli `M` of `D`-twisted `𝒢`-Higgs bundles over `Sch/S`: a point `(T, E)` of
`Bun_𝒢` with a `𝒢`-equivariant `φ : E → 𝔤_D` over `X`, a section of `ad(E) ⊗ D` on `X ×_S T`.
See more: ngo-lemme-fondamental, Définition 4.2.1.
Catalogue: nt-def-hitchin-moduli-space-of-higgs-bundles. -/
structure HitchinModuli (𝔤D : Over X) [ModObj 𝒢 𝔤D] where
  /-- The point `(T, E)` of `Bun_𝒢`. -/ toBun : Bun p 𝒢
  /-- The Higgs field `φ : E → 𝔤_D`. -/ field : toBun.torsor.tot ⟶ 𝔤D
  [isModHom : IsModHom 𝒢 field]

attribute [instance] HitchinModuli.isModHom

namespace HitchinModuli

variable {p 𝒢} {𝔤D : Over X} [ModObj 𝒢 𝔤D]

/-- A morphism of `M`: a morphism of `Bun_𝒢` whose map of torsors carries `φ'` back to `φ`.
See more: ngo-lemme-fondamental, Définition 4.2.1.
Catalogue: nt-def-hitchin-moduli-space-of-higgs-bundles. -/
@[ext]
structure Hom (E E' : HitchinModuli p 𝒢 𝔤D) where
  /-- The morphism of `Bun_𝒢`. -/ toHom : Bun.Hom E.toBun E'.toBun
  comm : toHom.tot ≫ E'.field = E.field

/-- `M` as a category (fibred in groupoids over `Sch/S`).
See more: ngo-lemme-fondamental, Définition 4.2.1.
Catalogue: nt-def-hitchin-moduli-space-of-higgs-bundles. -/
instance : Category (HitchinModuli p 𝒢 𝔤D) where
  Hom := Hom
  id E := ⟨𝟙 E.toBun, Category.id_comp E.field⟩
  comp {_ _ E₃} f g :=
    { toHom := CategoryStruct.comp (obj := Bun p 𝒢) (Hom.toHom f) (Hom.toHom g)
      comm := by
        change (f.toHom.tot ≫ g.toHom.tot) ≫ E₃.field = _
        rw [Category.assoc, g.comm, f.comm] }
  id_comp f := Hom.ext (Category.id_comp (obj := Bun p 𝒢) (Hom.toHom f))
  comp_id f := Hom.ext (Category.comp_id (obj := Bun p 𝒢) (Hom.toHom f))
  assoc f g h :=
    Hom.ext (Category.assoc (obj := Bun p 𝒢) (Hom.toHom f) (Hom.toHom g) (Hom.toHom h))

/-- The projection `M → Bun_𝒢`, `(E, φ) ↦ E`.
See more: ngo-lemme-fondamental, Définition 4.2.1.
Catalogue: nt-def-hitchin-moduli-space-of-higgs-bundles. -/
def forget : HitchinModuli p 𝒢 𝔤D ⥤ Bun p 𝒢 where
  obj E := E.toBun
  map f := Hom.toHom f

/-- `Aut(E, φ)`: the automorphisms of `(E, φ)` in `M` lying over `𝟙_T`, i.e. the `𝒢`-equivariant
automorphisms of `E` over `X ×_S T` fixing `φ` (the kernel of `Aut(E, φ) → Aut_S(T)`).
See more: ngo-lemme-fondamental, §4.11, unnumbered (opening paragraphs).
Catalogue: nt-con-automorphism-group-scheme-of-a-higgs-bundle. -/
def aut (E : HitchinModuli p 𝒢 𝔤D) : Subgroup (Aut E) :=
  ((forget ⋙ Bun.toBase).mapAut E).ker

end HitchinModuli

/-- The Hitchin base `A` over `Sch/S`: `A(T) = Hom_X(X ×_S T, 𝔠_D)`, the `T`-families of global
sections of `𝔠_D`; `T' → T` acts by pulling back along `X ×_S T' → X ×_S T`.
See more: ngo-lemme-fondamental, 4.2.3.
See more: beilinson-drinfeld-hitchin, section 2.4.1.
See more: beilinson-drinfeld-hitchin, §2.2.2.
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.5, unnumbered.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
See more: simpson-moduli-ii, p. 20, prose (§6, ⸢Hitchin's proper map⸣).
Catalogue: nt-def-hitchin-base. -/
def hitchinBase (𝔠D : Over X) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := (Over.pullback p).obj T.unop ⟶ 𝔠D
  map f := TypeCat.ofHom fun a => (Over.pullback p).map f.unop ≫ a
  map_id T := by
    ext a
    change ((Over.pullback p).map (𝟙 T.unop) ≫ a).left = a.left
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp f g := by
    ext a
    change ((Over.pullback p).map (g.unop ≫ f.unop) ≫ a).left =
      ((Over.pullback p).map g.unop ≫ (Over.pullback p).map f.unop ≫ a).left
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

variable {𝒢} in
/-- The Hitchin map `f : M → A` as its graph: `a ∈ A(T)` is the image of the Higgs bundle
`(E, φ)` on `Y = X ×_S T` iff `a ∘ π_E = χ ∘ φ` for the Chevalley map `χ : 𝔤_D → 𝔠_D`, which is
`𝒢`-invariant (`hχ : χ(g · x) = χ(x)`); the invariance is what lets `χ ∘ φ` descend to `Y`.
See more: ngo-lemme-fondamental, 4.2.3.
See more: beilinson-drinfeld-hitchin, section 2.4.1.
See more: beilinson-drinfeld-hitchin, §2.2.2.
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.5, unnumbered.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
See more: simpson-moduli-ii, p. 20, prose (§6, ⸢Hitchin's proper map⸣).
Catalogue: nt-def-hitchin-base. -/
def IsHitchinImage {𝔤D 𝔠D Y : Over X} [ModObj 𝒢 𝔤D] (χ : 𝔤D ⟶ 𝔠D)
    (_hχ : ModObj.smul (M := 𝒢) (X := 𝔤D) ≫ χ = snd 𝒢 𝔤D ≫ χ) (E : Scheme.Torsor 𝒢 Y)
    (φ : E.tot ⟶ 𝔤D) (a : Y ⟶ 𝔠D) : Prop :=
  E.proj ≫ a = φ ≫ χ

namespace HitchinModuli

variable {p 𝒢} {𝔤D : Over X} [ModObj 𝒢 𝔤D]

/-- The Higgs bundle `(E, φ)` over `T`, for a `𝒢`-torsor `E` on `X ×_S T` and an equivariant
`φ : E → 𝔤_D`, as a point of `M`.
See more: ngo-lemme-fondamental, Définition 4.2.1.
Catalogue: nt-def-hitchin-moduli-space-of-higgs-bundles. -/
def ofTorsor (T : Over S) (E : Scheme.Torsor 𝒢 ((Over.pullback p).obj T)) (φ : E.tot ⟶ 𝔤D)
    (h : IsModHom 𝒢 φ) : HitchinModuli p 𝒢 𝔤D :=
  haveI := h
  { toBun := ⟨T, E⟩, field := φ }

end HitchinModuli

/-- A Kostant–Hitchin section `σ : A → M` of the Hitchin map, for a `𝒢`-invariant `χ`: over each
`a ∈ A(T)` a Higgs bundle `σ(a) = (E_a, φ_a)` on `X ×_S T` with Hitchin image `a`, compatible with
base change: for `f : T' → T` a morphism `σ(a ∘ (X ×_S f)) → σ(a)` of `M` over `f`, functorial in
`f` (so `σ : A → M` is a morphism of stacks; Ngô builds `σ_{D'}` from the Kostant section and `D'`;
the carrier is any section of the Hitchin map).
See more: ngo-lemme-fondamental, 4.2.4.
Catalogue: nt-con-hitchin-section. -/
structure HitchinSection {𝔤D 𝔠D : Over X} [ModObj 𝒢 𝔤D] (χ : 𝔤D ⟶ 𝔠D)
    (hχ : ModObj.smul (M := 𝒢) (X := 𝔤D) ≫ χ = snd 𝒢 𝔤D ≫ χ) where
  /-- The torsor `E_a`. -/ torsor (T : Over S) (a : (Over.pullback p).obj T ⟶ 𝔠D) :
    Scheme.Torsor 𝒢 ((Over.pullback p).obj T)
  /-- The Higgs field `φ_a`. -/
  field (T : Over S) (a : (Over.pullback p).obj T ⟶ 𝔠D) : (torsor T a).tot ⟶ 𝔤D
  isModHom (T : Over S) (a : (Over.pullback p).obj T ⟶ 𝔠D) : IsModHom 𝒢 (field T a)
  isHitchinImage (T : Over S) (a : (Over.pullback p).obj T ⟶ 𝔠D) :
    IsHitchinImage χ hχ (torsor T a) (field T a) a
  /-- The base-change morphism `σ(a ∘ (X ×_S f)) → σ(a)` of `M`. -/
  map {T' T : Over S} (f : T' ⟶ T) (a : (Over.pullback p).obj T ⟶ 𝔠D) :
    HitchinModuli.ofTorsor T' (torsor T' ((Over.pullback p).map f ≫ a))
        (field T' ((Over.pullback p).map f ≫ a)) (isModHom T' ((Over.pullback p).map f ≫ a)) ⟶
      HitchinModuli.ofTorsor T (torsor T a) (field T a) (isModHom T a)
  map_base {T' T : Over S} (f : T' ⟶ T) (a : (Over.pullback p).obj T ⟶ 𝔠D) :
    Bun.Hom.base (HitchinModuli.Hom.toHom (map f a)) = f
  /-- `σ` preserves identities: `σ.map (𝟙 T) a` is the transport along `a ∘ (X ×_S 𝟙) = a`. -/
  map_id (T : Over S) (a : (Over.pullback p).obj T ⟶ 𝔠D) :
    map (𝟙 T) a = eqToHom (congrArg
      (fun b => HitchinModuli.ofTorsor T (torsor T b) (field T b) (isModHom T b))
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp]))
  /-- `σ` preserves composites: `σ.map (g ≫ f) a = σ.map g (a ∘ (X ×_S f)) ≫ σ.map f a`, up to
  the transport along `a ∘ (X ×_S (g ≫ f)) = a ∘ (X ×_S f) ∘ (X ×_S g)`. -/
  map_comp {T'' T' T : Over S} (g : T'' ⟶ T') (f : T' ⟶ T) (a : (Over.pullback p).obj T ⟶ 𝔠D) :
    map (g ≫ f) a = eqToHom (congrArg
      (fun b => HitchinModuli.ofTorsor T'' (torsor T'' b) (field T'' b) (isModHom T'' b))
      (by rw [CategoryTheory.Functor.map_comp, Category.assoc])) ≫
        map g ((Over.pullback p).map f ≫ a) ≫ map f a

/-- The universal spectral polynomial `t^r - a₁ t^{r-1} + a₂ t^{r-2} - ⋯ + (-1)^r a_r` over
`R[a₁, …, a_r]` (`a_{i+1}` is `MvPolynomial.X i`).
See more: ngo-lemme-fondamental, 4.4.1.
Catalogue: nt-con-spectral-curve. -/
def spectralPolynomial (r : ℕ) (R : Type u) [CommRing R] : Polynomial (MvPolynomial (Fin r) R) :=
  Polynomial.X ^ r + ∑ i : Fin r,
    Polynomial.C ((-1) ^ (i.1 + 1) * MvPolynomial.X i) * Polynomial.X ^ (r - 1 - i.1)

/-- The universal spectral cover `Spec R[a][t]/(t^r - a₁t^{r-1} + ⋯) → 𝔸^r_R` (`GL_r`, `𝔠 = 𝔸^r`).
See more: ngo-lemme-fondamental, 4.4.1.
Catalogue: nt-con-spectral-curve. -/
def universalSpectralCover (r : ℕ) (R : Type u) [CommRing R] :
    Spec (.of (AdjoinRoot (spectralPolynomial r R))) ⟶ Spec (.of (MvPolynomial (Fin r) R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

/-- The global cameral cover over `a ∈ A(T)`: `X̃_a = (X ×_S T) ×_{a, 𝔠_D, π} 𝔱_D → X ×_S T`, the
base change of `π : 𝔱_D → 𝔠_D` along `(x, t) ↦ a(x, t)` (Donagi's `π_a` for `T = Spec k̄`), for `W`
acting on `𝔱_D` over `X` with `π` `W`-invariant, with the induced `W`-action `w (y, x) = (y, w x)`
(the underlying cover is `Scheme.cameralCover π a`).
See more: ngo-lemme-fondamental, §4.5, p. 60, unnumbered.
Catalogue: nt-con-cameral-cover-2. -/
def hitchinCameralCover {W : Type*} [Group W] (𝔱D : Action (Over X) W) {𝔠D : Over X}
    (π : 𝔱D.V ⟶ 𝔠D) (hπ : ∀ w, 𝔱D.ρ w ≫ π = π) {T : Over S}
    (a : (Over.pullback p).obj T ⟶ 𝔠D) : Action (Over ((Over.pullback p).obj T).left) W where
  V := Scheme.cameralCover π.left a.left
  ρ :=
    { toFun w := Over.homMk (pullback.lift (W := pullback a.left π.left)
          (pullback.fst a.left π.left)
          (pullback.snd a.left π.left ≫ (𝔱D.ρ w).left)
          (pullback.condition.trans (by rw [Category.assoc, ← Over.comp_left, hπ w])))
          (pullback.lift_fst _ _ _)
      map_one' := by
        unfold Scheme.cameralCover
        refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
        · change pullback.lift _ _ _ ≫ _ = 𝟙 _ ≫ _
          rw [pullback.lift_fst, Category.id_comp]
        · change pullback.lift _ _ _ ≫ _ = 𝟙 _ ≫ _
          rw [pullback.lift_snd, map_one, End.one_def, Over.id_left, Category.comp_id,
            Category.id_comp]
      map_mul' w w' := by
        unfold Scheme.cameralCover
        refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
        · change pullback.lift _ _ _ ≫ _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ _
          rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
        · change pullback.lift _ _ _ ≫ _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ _
          rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc,
            pullback.lift_snd, Category.assoc, map_mul, End.mul_def, Over.comp_left] }

/-- The open `(X - v) ×_S T` of `X ×_S T`, for a closed point `v` of `X`.
See more: ngo-lemme-fondamental, §4.1, unnumbered.
Catalogue: nt-con-gluing-morphism-gv-bung. -/
abbrev Bun.awayOpen (v : X) (hv : IsClosed {v}) (T : Over S) :
    ((Over.pullback p).obj T).left.Opens :=
  ((Over.pullback p).obj T).hom ⁻¹ᵁ ⟨{v}ᶜ, hv.isOpen_compl⟩

/-- `X ×_S f : X ×_S T' → X ×_S T` maps `(X - v) ×_S T'` into `(X - v) ×_S T`.
See more: ngo-lemme-fondamental, §4.1, unnumbered.
Catalogue: nt-con-gluing-morphism-gv-bung. -/
lemma Bun.awayOpen_le_preimage (v : X) (hv : IsClosed {v}) {T' T : Over S} (f : T' ⟶ T) :
    Bun.awayOpen p v hv T' ≤ ((Over.pullback p).map f).left ⁻¹ᵁ Bun.awayOpen p v hv T := by
  rw [Bun.awayOpen, Bun.awayOpen, ← Scheme.Hom.comp_preimage, Over.w]

/-- The restriction `(X - v) ×_S T' → (X - v) ×_S T` of `X ×_S f`.
See more: ngo-lemme-fondamental, §4.1, unnumbered.
Catalogue: nt-con-gluing-morphism-gv-bung. -/
def Bun.awayRes (v : X) (hv : IsClosed {v}) {T' T : Over S} (f : T' ⟶ T) :
    (Bun.awayOpen p v hv T').toScheme ⟶ (Bun.awayOpen p v hv T).toScheme :=
  ((Over.pullback p).map f).left.resLE _ _ (Bun.awayOpen_le_preimage p v hv f)

/-- `Bun.awayRes` is the restriction of `X ×_S f` to the opens.
See more: ngo-lemme-fondamental, §4.1, unnumbered.
Catalogue: nt-con-gluing-morphism-gv-bung. -/
@[reassoc]
lemma Bun.awayRes_ι (v : X) (hv : IsClosed {v}) {T' T : Over S} (f : T' ⟶ T) :
    Bun.awayRes p v hv f ≫ (Bun.awayOpen p v hv T).ι =
      (Bun.awayOpen p v hv T').ι ≫ ((Over.pullback p).map f).left :=
  Scheme.Hom.resLE_comp_ι _ _

/-- A `T`-point of `G_v` in the Beauville–Laszlo model: a point `(T, E)` of `Bun_𝒢` with a section
of `E` over `(X - v) ×_S T` (`v` a closed point), i.e. a trivialisation away from `v`.
See more: ngo-lemme-fondamental, §4.1, unnumbered.
Catalogue: nt-con-gluing-morphism-gv-bung. -/
structure Bun.TrivializedAway (v : X) (hv : IsClosed {v}) where
  /-- The point `(T, E)` of `Bun_𝒢`. -/ toBun : Bun p 𝒢
  /-- The section of `E` over `(X - v) ×_S T`. -/
  triv : (Bun.awayOpen p v hv toBun.base).toScheme ⟶ toBun.torsor.tot.left
  triv_proj : triv ≫ toBun.torsor.proj.left = Scheme.Opens.ι _

namespace Bun.TrivializedAway

variable {p 𝒢} {v : X} {hv : IsClosed {v}}

/-- A morphism of `G_v` over `f : T' → T`: a morphism of `Bun_𝒢` over `f` carrying the section of
`E'` over `(X - v) ×_S T'` to the section of `E` over `(X - v) ×_S T` along `X ×_S f`.
See more: ngo-lemme-fondamental, §4.1, unnumbered.
Catalogue: nt-con-gluing-morphism-gv-bung. -/
@[ext]
structure Hom (F F' : Bun.TrivializedAway p 𝒢 v hv) where
  /-- The morphism of `Bun_𝒢`. -/ toHom : Bun.Hom F.toBun F'.toBun
  triv_comm : F.triv ≫ toHom.tot.left = Bun.awayRes p v hv toHom.base ≫ F'.triv

/-- `G_v` as a category (fibred in groupoids over `Sch/S`).
See more: ngo-lemme-fondamental, §4.1, unnumbered.
Catalogue: nt-con-gluing-morphism-gv-bung. -/
instance : Category (Bun.TrivializedAway p 𝒢 v hv) where
  Hom := Hom
  id F := ⟨𝟙 F.toBun, by
    have h : Bun.awayRes p v hv (𝟙 F.toBun.base) = 𝟙 _ := by
      rw [← cancel_mono (Scheme.Opens.ι _), Bun.awayRes_ι, CategoryTheory.Functor.map_id,
        Over.id_left, Category.id_comp, Category.comp_id]
    exact (Category.comp_id F.triv).trans (h ▸ (Category.id_comp F.triv).symm)⟩
  comp {F _ F''} f g := ⟨CategoryStruct.comp (obj := Bun p 𝒢) f.toHom g.toHom, by
    have h : Bun.awayRes p v hv (f.toHom.base ≫ g.toHom.base) =
        Bun.awayRes p v hv f.toHom.base ≫ Bun.awayRes p v hv g.toHom.base := by
      rw [← cancel_mono (Scheme.Opens.ι _), Bun.awayRes_ι, Category.assoc, Bun.awayRes_ι,
        Bun.awayRes_ι_assoc, CategoryTheory.Functor.map_comp, Over.comp_left]
    change F.triv ≫ (f.toHom.tot ≫ g.toHom.tot).left =
      Bun.awayRes p v hv (f.toHom.base ≫ g.toHom.base) ≫ F''.triv
    rw [Over.comp_left, ← Category.assoc, f.triv_comm, Category.assoc, g.triv_comm, h,
      Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp (obj := Bun p 𝒢) f.toHom)
  comp_id f := Hom.ext (Category.comp_id (obj := Bun p 𝒢) f.toHom)
  assoc f g h := Hom.ext (Category.assoc (obj := Bun p 𝒢) f.toHom g.toHom h.toHom)

end Bun.TrivializedAway

/-- The gluing morphism `ζ : G_v → Bun_𝒢`: a torsor trivialised away from `v` (glued from the
formal datum at `v` and the trivial torsor on `X - v`) as a point of `Bun_𝒢`, as a functor over
`Sch/S` (it forgets the section).
See more: ngo-lemme-fondamental, §4.1, unnumbered.
Catalogue: nt-con-gluing-morphism-gv-bung. -/
def Bun.gluing (v : X) (hv : IsClosed {v}) : Bun.TrivializedAway p 𝒢 v hv ⥤ Bun p 𝒢 where
  obj F := F.toBun
  map f := Bun.TrivializedAway.Hom.toHom f

end AlgebraicGeometry

import Canon.CategoryTheory.Enriched.DayConvolution
import Canon.CategoryTheory.Enriched.DayConvolution.Sanity
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory Limits EnrichedCopresheaf
open scoped MonoidalClosed

namespace HT.Witnesses.CategoryTheory.Enriched.DayConvolution

/-- The objects of the injection category `I`: natural numbers `n`, standing for `{1, …, n}`. -/
structure Inj where
  /-- The cardinality. -/
  n : ℕ

/-- The injection category `I`: morphisms `m → n` the injections `Fin m ↪ Fin n`. -/
instance : Category Inj where
  Hom a b := Fin a.n ↪ Fin b.n
  id _ := Function.Embedding.refl _
  comp f g := f.trans g

/-- `I` as a `Type`-enriched category. -/
instance : EnrichedCategory (Type) Inj := enrichedCategoryTypeOfCategory Inj

/-- The dimension function `dim n = n` of `I`: there are no injections `Fin m ↪ Fin n` for
`n < m`, and objects of equal dimension are equal. -/

def dimInj : DimensionFunction (Type) Inj where
  dim a := a.n
  isInitial_hom d e h := (Types.initial_iff_empty _).2 ⟨fun f => by
    have := Fintype.card_le_of_embedding (f : Fin d.n ↪ Fin e.n)
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact absurd this (not_le.2 h)⟩
  iso_of_dim_eq d e h := by
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain rfl : d = e := h
    exact ⟨Iso.refl _⟩
  rep m := ⟨m⟩
  dim_rep _ := rfl

/-- The object `2` of `I_{≤ 2}`. -/
def injLeTwo : EnrichedCategory.FullSubcategory (fun d : Inj => dimInj.dim d ≤ 2) :=
  ⟨dimInj.rep 2, le_of_eq (dimInj.dim_rep 2)⟩

/-- The empty injection `0 → 1`. -/
def emb01 : Fin 0 ↪ Fin 1 := ⟨Fin.elim0, fun a => a.elim0⟩

/-- The restriction `I(1, -) ⟶ I(0, -)` along `0 → 1`. -/
noncomputable def restrictRep :
    EnrichedCopresheaf.Hom (representable (V := Type) (⟨1⟩ : Inj)) (representable ⟨0⟩) where
  app _ := ↾fun f => emb01.trans f
  naturality d e := by
    ext p
    exact Function.Embedding.ext fun a => a.elim0

/-- The tensoring `I(1, -) ⊗ Bool`. -/
noncomputable def tensoringRepBool : Tensoring (representable (V := Type) (⟨1⟩ : Inj)) Bool :=
  tensoring _ _

/-- `ℕ` as a discrete `Type`-enriched category. -/
instance : EnrichedCategory (Type) (Discrete ℕ) := enrichedCategoryTypeOfCategory _

/-- The hom-objects of discrete `ℕ` have at most one element. -/
instance (d e : Discrete ℕ) : Subsingleton (d ⟶[Type] e) :=
  inferInstanceAs (Subsingleton (d ⟶ e))

/-- Addition, the symmetric monoidal structure of discrete `ℕ`. -/
def addFunctor : EnrichedFunctor (Type)
    (EnrichedTensorProduct (Type) (Discrete ℕ) (Discrete ℕ)) (Discrete ℕ) where
  obj p := ⟨(p : Discrete ℕ × Discrete ℕ).1.as + (p : Discrete ℕ × Discrete ℕ).2.as⟩
  map p q := ↾fun φ => Discrete.eqToHom
    (congrArg₂ (· + ·) (Discrete.eq_of_hom φ.1) (Discrete.eq_of_hom φ.2))
  map_id _ := by ext; exact Subsingleton.elim _ _
  map_comp _ _ _ := by ext; exact Subsingleton.elim _ _

/-- A graded set `F` with transports `tr` along equalities of degrees, as a `Type`-functor on
discrete `ℕ`. -/
def graded (F : ℕ → Type) (tr : ∀ {m n : ℕ}, m = n → F m → F n)
    (tr_rfl : ∀ {m : ℕ} (x : F m), tr rfl x = x)
    (tr_tr : ∀ {m n k : ℕ} (h : m = n) (h' : n = k) (x : F m),
      tr h' (tr h x) = tr (h.trans h') x) :
    EnrichedCopresheaf (Type) (Discrete ℕ) where
  obj d := F d.as
  map d e := ↾fun φ => ↾fun x => tr (Discrete.eq_of_hom φ) x
  map_id d := by
    ext u
    refine TypeCat.Hom.ext (TypeCat.Fun.ext ?_)
    funext x
    exact tr_rfl x
  map_comp d e f := by
    ext ⟨φ, ψ⟩
    refine TypeCat.Hom.ext (TypeCat.Fun.ext ?_)
    funext x
    exact (tr_tr _ _ x).symm

/-- Maps into a subsingleton form a subsingleton. -/
instance {A B : Type} [Subsingleton B] : Subsingleton (A ⟶ B) :=
  ⟨fun f g => by
    ext a
    exact Subsingleton.elim _ _⟩

/-- The underlying category of discrete `ℕ` is thin. -/
instance (a b : Discrete ℕ) :
    Subsingleton (ForgetEnrichment.of (Type) a ⟶ ForgetEnrichment.of (Type) b) :=
  inferInstanceAs (Subsingleton (𝟙_ (Type) ⟶ (a ⟶[Type] b)))

/-- The action of an endomorphism of discrete `ℕ` is the identity. -/
lemma act_self (Z : EnrichedCopresheaf (Type) (Discrete ℕ)) (d : Discrete ℕ)
    (φ : d ⟶[Type] d) (z : Z.obj d) : MonoidalClosed.uncurry (Z.map d d) (z, φ) = z := by
  have h := congrArg MonoidalClosed.uncurry (Z.map_id d)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_id,
    MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry] at h
  have := types_congr_hom h (z, PUnit.unit)
  simp only [ConcreteCategory.comp_apply] at this
  rw [Subsingleton.elim φ (eId (Type) d PUnit.unit)]
  exact this

/-- The action of a morphism of discrete `ℕ` does not depend on the morphism. -/
lemma act_eq (Z : EnrichedCopresheaf (Type) (Discrete ℕ)) {d e : Discrete ℕ}
    (φ φ' : d ⟶[Type] e) (z : Z.obj d) :
    MonoidalClosed.uncurry (Z.map d e) (z, φ) = MonoidalClosed.uncurry (Z.map d e) (z, φ') := by
  rw [Subsingleton.elim φ φ']

/-- Two successive actions are one action. -/
lemma act_act (Z : EnrichedCopresheaf (Type) (Discrete ℕ)) {d e f : Discrete ℕ}
    (φ : d ⟶[Type] e) (ψ : e ⟶[Type] f) (χ : d ⟶[Type] f) (z : Z.obj d) :
    MonoidalClosed.uncurry (Z.map e f) (MonoidalClosed.uncurry (Z.map d e) (z, φ), ψ) =
      MonoidalClosed.uncurry (Z.map d f) (z, χ) := by
  obtain ⟨d⟩ := d
  obtain ⟨e⟩ := e
  obtain ⟨f⟩ := f
  obtain rfl : d = e := Discrete.eq_of_hom φ
  obtain rfl : d = f := Discrete.eq_of_hom ψ
  rw [act_self, act_self, act_self]

/-- The action of a morphism of discrete `ℕ` is injective. -/
lemma act_injective (Z : EnrichedCopresheaf (Type) (Discrete ℕ)) {d e : Discrete ℕ}
    (φ : d ⟶[Type] e) {z z' : Z.obj d}
    (h : MonoidalClosed.uncurry (Z.map d e) (z, φ) = MonoidalClosed.uncurry (Z.map d e) (z', φ)) :
    z = z' := by
  obtain ⟨d⟩ := d
  obtain ⟨e⟩ := e
  obtain rfl : d = e := Discrete.eq_of_hom φ
  rwa [act_self, act_self] at h

/-- Elementwise naturality of a morphism of `D*`. -/
lemma hom_act {Z Z' : EnrichedCopresheaf (Type) (Discrete ℕ)} (f : Z ⟶ Z') {d e : Discrete ℕ}
    (φ : d ⟶[Type] e) (z : Z.obj d) :
    f.app e (MonoidalClosed.uncurry (Z.map d e) (z, φ)) =
      MonoidalClosed.uncurry (Z'.map d e) (f.app d z, φ) :=
  (types_congr_hom (f.naturality d e) (z, φ)).symm

/-- Binary words, graded by length. -/
def words : EnrichedCopresheaf (Type) (Discrete ℕ) :=
  graded (fun n => Fin n → Bool) (fun h w => w ∘ Fin.cast h.symm) (fun _ => rfl)
    (fun _ _ _ => rfl)

/-- Concatenation of words, a bimorphism `(words, words) → words`. -/
def concat : Bimorphism addFunctor words words words where
  app d e := ↾fun w => Fin.append w.1 w.2
  naturality d d' e e' := by
    ext ⟨⟨x, y⟩, φ, ψ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain ⟨d'⟩ := d'
    obtain ⟨e'⟩ := e'
    obtain rfl : d = d' := Discrete.eq_of_hom φ
    obtain rfl : e = e' := Discrete.eq_of_hom ψ
    rfl

variable (X Y : EnrichedCopresheaf (Type) (Discrete ℕ))

/-- The degree-`n` part `∐_{p + q = n} X(p) × Y(q)` of the graded tensor product. -/
def BoxObj (n : ℕ) : Type :=
  Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, X.obj ⟨pq.1.1⟩ × Y.obj ⟨pq.1.2⟩

/-- The graded tensor product `X □ Y`. -/
def box : EnrichedCopresheaf (Type) (Discrete ℕ) :=
  graded (BoxObj X Y) (fun h t => ⟨⟨t.1.1, t.1.2.trans h⟩, t.2⟩) (fun _ => rfl)
    (fun _ _ _ => rfl)

/-- The bimorphism `X(p) × Y(q) → (X □ Y)(p + q)`. -/
def boxBimorphism : Bimorphism addFunctor X Y (box X Y) where
  app d e := ↾fun xy => (⟨⟨(d.as, e.as), rfl⟩, xy.1, xy.2⟩ : BoxObj X Y (d.as + e.as))
  naturality d d' e e' := by
    ext ⟨⟨x, y⟩, φ, ψ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain ⟨d'⟩ := d'
    obtain ⟨e'⟩ := e'
    obtain rfl : d = d' := Discrete.eq_of_hom φ
    obtain rfl : e = e' := Discrete.eq_of_hom ψ
    show (⟨⟨(d, e), rfl⟩, MonoidalClosed.uncurry (X.map ⟨d⟩ ⟨d⟩) (x, φ),
      MonoidalClosed.uncurry (Y.map ⟨e⟩ ⟨e⟩) (y, ψ)⟩ : BoxObj X Y (d + e)) =
        ⟨⟨(d, e), rfl⟩, x, y⟩
    rw [act_self, act_self]

/-- The morphism `X □ Y → Z` induced by a bimorphism `b : (X, Y) → Z`. -/
noncomputable def boxDesc {Z : EnrichedCopresheaf (Type) (Discrete ℕ)}
    (b : Bimorphism addFunctor X Y Z) : EnrichedCopresheaf.Hom (box X Y) Z :=
  Hom.mk (fun n => ↾fun t => MonoidalClosed.uncurry (Z.map ⟨t.1.1.1 + t.1.1.2⟩ n)
      (b.app ⟨t.1.1.1⟩ ⟨t.1.1.2⟩ (t.2.1, t.2.2), Discrete.eqToHom t.1.2)) (fun d e => by
    ext ⟨t, φ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain rfl : d = e := Discrete.eq_of_hom φ
    show MonoidalClosed.uncurry (Z.map _ _) (MonoidalClosed.uncurry (Z.map _ _)
      (b.app ⟨t.1.1.1⟩ ⟨t.1.1.2⟩ (t.2.1, t.2.2), _), φ) =
        MonoidalClosed.uncurry (Z.map _ _) (b.app ⟨t.1.1.1⟩ ⟨t.1.1.2⟩ (t.2.1, t.2.2), _)
    exact (act_self Z _ _ _).trans (act_eq Z _ _ _))

/-- The bimorphism `(X, Y) → X □ Y` is universal. -/
theorem boxBimorphism_isUniversal : (boxBimorphism X Y).IsUniversal := by
  intro Z
  refine ⟨fun f g h => ?_, fun b => ⟨boxDesc X Y b, ?_⟩⟩
  · apply Hom.ext
    funext n
    obtain ⟨n⟩ := n
    ext t
    rcases t with ⟨a, x, y⟩
    rcases a with ⟨pq, hpq⟩
    change pq.1 + pq.2 = n at hpq
    subst hpq
    exact types_congr_hom (congrArg (fun c => Bimorphism.app c ⟨pq.1⟩ ⟨pq.2⟩) h) (x, y)
  · ext d e ⟨x, y⟩
    exact act_self Z _ _ _

/-- The graded tensor product `X □ Y` with its universal bimorphism. -/
noncomputable def boxProduct : BoxProduct addFunctor X Y :=
  ⟨box X Y, boxBimorphism X Y, boxBimorphism_isUniversal X Y⟩

/-- The Day convolution square `words □ words` of the graded set of binary words. -/
noncomputable def wordsBoxProduct : BoxProduct addFunctor words words :=
  boxProduct words words

/-- The point `𝟙 → D(a, b)` of discrete `ℕ` given by an equality `a = b`. -/
def pt {a b : Discrete ℕ} (h : a.as = b.as) : 𝟙_ (Type) ⟶ (a ⟶[Type] b) :=
  ↾fun _ => Discrete.eqToHom h

/-- The unit object `0` of discrete `ℕ`. -/
def zeroD : Discrete ℕ := ⟨0⟩

/-- The right unit bimorphism `X(d) × D(0, e) → X(d + e)`. -/
noncomputable def rightUnitBim : Bimorphism addFunctor X (representable zeroD) X where
  app d e := ↾fun xy => MonoidalClosed.uncurry (X.map d (addFunctor.obj (d, e)))
    (xy.1, Discrete.eqToHom (show d.as = d.as + e.as by
      rw [← Discrete.eq_of_hom xy.2]; rfl))
  naturality d d' e e' := by
    ext ⟨⟨x, y⟩, φ, ψ⟩
    have h1 : d.as = d'.as := Discrete.eq_of_hom φ
    have h2 : e.as = e'.as := Discrete.eq_of_hom ψ
    have h3 : 0 = e.as := Discrete.eq_of_hom y
    have χ : d ⟶[Type] addFunctor.obj (d', e') :=
      Discrete.eqToHom (show d.as = d'.as + e'.as by omega)
    exact (act_act X _ _ χ x).trans (act_act X _ _ χ x).symm

/-- The identity point of `0`, an element of `0*(0) = D(0, 0)`. -/
def pt0 : zeroD ⟶[Type] zeroD := Discrete.eqToHom rfl

/-- The right unit bimorphism `(X, 0*) → X` is universal. -/
theorem rightUnitBim_isUniversal : (rightUnitBim X).IsUniversal := by
  intro Z
  refine ⟨fun f g h => ?_,
    fun b => ⟨Hom.mk (fun d => ↾fun x => b.app d zeroD (x, pt0)) ?_, ?_⟩⟩
  · apply Hom.ext
    funext d
    ext x
    have := types_congr_hom (congrArg (fun c => Bimorphism.app c d zeroD) h) (x, pt0)
    exact act_injective Z
      (Discrete.eqToHom (show d.as = d.as + 0 from rfl) : d ⟶[Type] addFunctor.obj (d, zeroD))
      ((hom_act f _ x).symm.trans (this.trans (hom_act g _ x)))
  · intro d e
    ext ⟨x, φ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain rfl : d = e := Discrete.eq_of_hom φ
    show MonoidalClosed.uncurry (Z.map _ _) (b.app ⟨d⟩ zeroD (x, pt0), φ) =
      b.app ⟨d⟩ zeroD (MonoidalClosed.uncurry (X.map _ _) (x, φ), pt0)
    rw [act_self]
    exact act_self Z ⟨d⟩ φ _
  · ext d e ⟨x, y⟩
    obtain ⟨e⟩ := e
    obtain rfl : 0 = e := Discrete.eq_of_hom y
    exact congrArg (fun w => b.app d zeroD w)
      (Prod.ext (act_self X d _ x) (Subsingleton.elim (α := zeroD ⟶[Type] zeroD) _ _))

/-- The left unit bimorphism `D(0, d) × Y(e) → Y(d + e)`. -/
noncomputable def leftUnitBim : Bimorphism addFunctor (representable zeroD) Y Y where
  app d e := ↾fun xy => MonoidalClosed.uncurry (Y.map e (addFunctor.obj (d, e)))
    (xy.2, Discrete.eqToHom (show e.as = d.as + e.as by
      have h : 0 = d.as := Discrete.eq_of_hom xy.1
      omega))
  naturality d d' e e' := by
    ext ⟨⟨x, y⟩, φ, ψ⟩
    have h1 : d.as = d'.as := Discrete.eq_of_hom φ
    have h2 : e.as = e'.as := Discrete.eq_of_hom ψ
    have h3 : 0 = d.as := Discrete.eq_of_hom x
    have χ : e ⟶[Type] addFunctor.obj (d', e') :=
      Discrete.eqToHom (show e.as = d'.as + e'.as by omega)
    exact (act_act Y _ _ χ y).trans (act_act Y _ _ χ y).symm

/-- The left unit bimorphism `(0*, Y) → Y` is universal. -/
theorem leftUnitBim_isUniversal : (leftUnitBim Y).IsUniversal := by
  intro Z
  refine ⟨fun f g h => ?_, fun b => ⟨Hom.mk (fun d => ↾fun y =>
    MonoidalClosed.uncurry (Z.map (addFunctor.obj (zeroD, d)) d)
      (b.app zeroD d (pt0, y), Discrete.eqToHom (Nat.zero_add d.as))) ?_, ?_⟩⟩
  · apply Hom.ext
    funext d
    ext y
    have := types_congr_hom (congrArg (fun c => Bimorphism.app c zeroD d) h) (pt0, y)
    exact act_injective Z
      (Discrete.eqToHom (Nat.zero_add d.as).symm : d ⟶[Type] addFunctor.obj (zeroD, d))
      ((hom_act f _ y).symm.trans (this.trans (hom_act g _ y)))
  · intro d e
    ext ⟨y, φ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain rfl : d = e := Discrete.eq_of_hom φ
    show MonoidalClosed.uncurry (Z.map _ _) (MonoidalClosed.uncurry (Z.map _ _)
        (b.app zeroD ⟨d⟩ (pt0, y), Discrete.eqToHom (Nat.zero_add d)), φ) =
      MonoidalClosed.uncurry (Z.map _ _)
        (b.app zeroD ⟨d⟩ (pt0, MonoidalClosed.uncurry (Y.map _ _) (y, φ)),
          Discrete.eqToHom (Nat.zero_add d))
    rw [act_self, act_self]
  · ext d e ⟨y0, y⟩
    obtain ⟨d⟩ := d
    obtain rfl : 0 = d := Discrete.eq_of_hom y0
    have hp : e.as = 0 + e.as := (Nat.zero_add _).symm
    have key := DayConvolutionSanity.bimorphism_type_apply b zeroD zeroD e
      (addFunctor.obj (zeroD, e)) pt0 y pt0 (Discrete.eqToHom hp)
    have e1 : MonoidalClosed.uncurry ((representable (V := Type) zeroD).map zeroD zeroD)
        (pt0, pt0) = pt0 := Subsingleton.elim (α := zeroD ⟶[Type] zeroD) _ _
    rw [e1] at key
    show MonoidalClosed.uncurry (Z.map _ _)
        (b.app zeroD (addFunctor.obj (zeroD, e))
          (pt0, MonoidalClosed.uncurry (Y.map _ _) (y, Discrete.eqToHom hp)),
          Discrete.eqToHom (Nat.zero_add (0 + e.as))) = b.app zeroD e (y0, y)
    rw [key]
    exact (act_act Z _ _ (Discrete.eqToHom (rfl : 0 + e.as = 0 + e.as) :
        addFunctor.obj (zeroD, e) ⟶[Type] (⟨0 + e.as⟩ : Discrete ℕ)) _).trans
      ((act_self Z (addFunctor.obj (zeroD, e)) _ _).trans (congrArg (fun w => b.app zeroD e w)
        (Prod.ext (Subsingleton.elim (α := zeroD ⟶[Type] zeroD) _ _) rfl)))

/-- The swap `(X □ Y)(n) ≃ (Y □ X)(n)`. -/
def swapEquiv (n : ℕ) : BoxObj X Y n ≃ BoxObj Y X n where
  toFun t := ⟨⟨(t.1.1.2, t.1.1.1), (Nat.add_comm _ _).trans t.1.2⟩, t.2.2, t.2.1⟩
  invFun t := ⟨⟨(t.1.1.2, t.1.1.1), (Nat.add_comm _ _).trans t.1.2⟩, t.2.2, t.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The symmetry isomorphism `X □ Y ≅ Y □ X` of graded sets. -/
noncomputable def braidingIso : box X Y ≅ box Y X :=
  isoMk (fun d => (swapEquiv X Y d.as).toIso) (fun _ _ => by
    ext ⟨t, φ⟩
    rfl)

variable (Z : EnrichedCopresheaf (Type) (Discrete ℕ))

/-- The re-bracketing `(X □ (Y □ Z))(n) ≃ ((X □ Y) □ Z)(n)`. -/
def assocEquiv (n : ℕ) : BoxObj X (box Y Z) n ≃ BoxObj (box X Y) Z n where
  toFun t := ⟨⟨(t.1.1.1 + t.2.2.1.1.1, t.2.2.1.1.2), by
      have h := t.1.2
      have h' := t.2.2.1.2
      simp only at h h' ⊢
      omega⟩, ⟨⟨(t.1.1.1, t.2.2.1.1.1), rfl⟩, t.2.1, t.2.2.2.1⟩, t.2.2.2.2⟩
  invFun s := ⟨⟨(s.2.1.1.1.1, s.2.1.1.1.2 + s.1.1.2), by
      have h := s.1.2
      have h' := s.2.1.1.2
      simp only at h h' ⊢
      omega⟩, s.2.1.2.1, ⟨⟨(s.2.1.1.1.2, s.1.1.2), rfl⟩, s.2.1.2.2, s.2.2⟩⟩
  left_inv t := by
    rcases t with ⟨a, x, w⟩
    rcases a with ⟨⟨p, qr⟩, h⟩
    rcases w with ⟨c, y, z⟩
    rcases c with ⟨⟨q, r⟩, h'⟩
    change q + r = qr at h'
    subst h'
    rfl
  right_inv s := by
    rcases s with ⟨a, w, z⟩
    rcases a with ⟨⟨pq, r⟩, h⟩
    rcases w with ⟨c, x, y⟩
    rcases c with ⟨⟨p, q⟩, h'⟩
    change p + q = pq at h'
    subst h'
    rfl

/-- The associativity isomorphism `X □ (Y □ Z) ≅ (X □ Y) □ Z` of graded sets. -/
noncomputable def associatorIso : box X (box Y Z) ≅ box (box X Y) Z :=
  isoMk (fun d => (assocEquiv X Y Z d.as).toIso) (fun _ _ => by
    ext ⟨t, φ⟩
    rfl)

/-- The coherence data of the Day convolution of graded sets. -/
noncomputable def gradedCoherence : BoxProduct.Coherence boxProduct where
  zero := zeroD
  leftUnitorD d := pt (Nat.zero_add d.as)
  leftUnitorDInv d := pt (Nat.zero_add d.as).symm
  rightUnitorD d := pt (Nat.add_zero d.as)
  rightUnitorDInv d := pt (Nat.add_zero d.as).symm
  leftUnitorD_leftUnitorDInv _ := Subsingleton.elim _ _
  leftUnitorDInv_leftUnitorD _ := Subsingleton.elim _ _
  rightUnitorD_rightUnitorDInv _ := Subsingleton.elim _ _
  rightUnitorDInv_rightUnitorD _ := Subsingleton.elim _ _
  rightUnit := rightUnitBim
  rightUnit_app X d e := by
    ext ⟨x, y⟩
    exact act_eq X _ _ x
  rightUnit_isUniversal := rightUnitBim_isUniversal
  leftUnit := leftUnitBim
  leftUnit_app Y d e := by
    ext ⟨y0, y⟩
    exact act_eq Y _ _ y
  leftUnit_isUniversal := leftUnitBim_isUniversal
  leftUnit_unit := by
    ext d e u
    exact Subsingleton.elim (α := zeroD ⟶[Type] addFunctor.obj (d, e)) _ _
  symm d e := pt (Nat.add_comm d.as e.as)
  symm_symm _ _ := Subsingleton.elim _ _
  assocD d e f := pt (Nat.add_assoc d.as e.as f.as)
  assocDInv d e f := pt (Nat.add_assoc d.as e.as f.as).symm
  assocD_assocDInv _ _ _ := Subsingleton.elim _ _
  assocDInv_assocD _ _ _ := Subsingleton.elim _ _
  symm_naturality _ _ _ _ := Subsingleton.elim _ _
  assocD_naturality _ _ _ _ _ _ := Subsingleton.elim _ _
  hexagon _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  leftUnitorD_naturality _ _ := Subsingleton.elim _ _
  rightUnitorD_naturality _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _
  braiding X Y := braidingIso X Y
  braiding_spec X Y d e := by
    ext ⟨x, y⟩
    rfl
  associator X Y Z := associatorIso X Y Z
  associator_spec X Y Z d e f := by
    ext ⟨x, y, z⟩
    rfl

end HT.Witnesses.CategoryTheory.Enriched.DayConvolution


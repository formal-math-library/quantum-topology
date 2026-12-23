/-
Defects between conformal nets.
-/
import Canon.ConformalNet.Axioms

/-!
# Defects

A defect from a net `A` to a net `B` is a functor on bicoloured intervals that is `A` on white
intervals and `B` on black ones and satisfies the axioms of a defect. The functor alone is called a
bicoloured net here: its values on genuinely bicoloured intervals are recorded, with the maps of
embeddings between these and those into them from white and from black intervals.

## Main definitions

* `ConformalNet.BicolouredNet`: functors on bicoloured intervals extending two nets.
* `ConformalNet.BicolouredNet.IsDefect`: the axioms of a defect.
* `ConformalNet.BicolouredNet.identity`: the identity defect of a net.
* `ConformalNet.BicolouredNet.Iso`: isomorphisms of defects that fix the two nets.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- A unital normal linear map of von Neumann algebras that commutes with the adjoint and is
multiplicative when `p` holds and antimultiplicative otherwise. These are the normal homomorphisms
of star algebras to the algebra itself when `p` holds, and to its opposite otherwise
(`ConformalNet.isOrientedHom_iff_starAlgHom`).

See more: bdh-conformal-nets-iv p.7
Convention: the condition on orientation enters as a proposition. -/
structure IsOrientedHom {M N : VonNeumannAlgCat.{0}} (p : Prop)
    (φ : M.Elements →ₗ[ℂ] N.Elements) : Prop where
  /-- It preserves the unit. -/
  map_one : φ 1 = 1
  /-- It commutes with the adjoint. -/
  map_star : ∀ x, φ (star x) = star (φ x)
  /-- It is multiplicative when `p` holds. -/
  map_mul : p → ∀ x y, φ (x * y) = φ x * φ y
  /-- It reverses products when `p` fails. -/
  map_mul_rev : ¬ p → ∀ x y, φ (x * y) = φ y * φ x
  /-- It is normal. -/
  normal : IsNormalMap fun x => ((φ x : N.Elements) : N.space →L[ℂ] N.space)

/-- The map of an embedding in a net. -/
theorem Net.isOrientedHom (A : Net) {I J : Interval} (f : Interval.Emb I J) :
    IsOrientedHom f.IsPreserving (A.map f) :=
  ⟨A.map_one f, A.map_star f, A.map_mul f, A.map_mul_rev f, A.map_normal f⟩

/-- A functor on bicoloured intervals that extends `A` on white intervals and `B` on black ones:
algebras for the genuinely bicoloured intervals and maps for the three kinds of embeddings into
them, homomorphisms or antihomomorphisms according to the orientations. Bicoloured nets are exactly
the functors on the bicoloured intervals of the source, smooth oriented intervals with two colours,
that extend two nets (`ConformalNet.BicolouredNet.exists_functor_intervals`); on segments of the
line these are the functors that extend `A` and `B` (`ConformalNet.BicolouredNet.bijOn_functor`).
The maps between genuinely bicoloured intervals are injective, which is the isotony that the source
asks of a defect. On white intervals its own evaluation defect is injective only if the net is
irreducible (`ConformalNet.Net.IsEvaluation.isDefect_and_injective_white_iff`).

See more: bdh-conformal-nets-iv p.8
See more: bdh-conformal-nets-iv p.7
See more: standard notion (Bartels, Douglas, Henriques, Conformal nets III, Definition 1.7)
Convention: the source's functor extending two nets, before the axioms of a defect but for isotony, which Definition 1.7, (i) asks of genuinely bicoloured intervals only; a defect is one with `IsDefect`, asked where needed; values on white and black intervals are those of `A` and `B`, not recorded again. -/
structure BicolouredNet (A B : Net) where
  /-- The algebra of a genuinely bicoloured interval. -/
  alg : BiInterval → VonNeumannAlgCat.{0}
  /-- The map of an embedding of genuinely bicoloured intervals. -/
  map : ∀ {I J : BiInterval}, BiInterval.Emb I J → ((alg I).Elements →ₗ[ℂ] (alg J).Elements)
  /-- The map of a white interval in a genuinely bicoloured one. -/
  white : ∀ {K : Interval} {I : BiInterval},
    BiInterval.WhiteEmb K I → ((A.alg K).Elements →ₗ[ℂ] (alg I).Elements)
  /-- The map of a black interval in a genuinely bicoloured one. -/
  black : ∀ {K : Interval} {I : BiInterval},
    BiInterval.BlackEmb K I → ((B.alg K).Elements →ₗ[ℂ] (alg I).Elements)
  /-- Homomorphism or antihomomorphism, according to the orientations. -/
  map_oriented : ∀ {I J : BiInterval} (f : BiInterval.Emb I J),
    IsOrientedHom f.IsPreserving (map f)
  /-- The same for white intervals. -/
  white_oriented : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
    IsOrientedHom g.IsPreserving (white g)
  /-- The same for black intervals. -/
  black_oriented : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I),
    IsOrientedHom g.IsPreserving (black g)
  /-- Isotony. -/
  map_injective : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), Function.Injective (map f)
  /-- The identity embedding gives the identity. -/
  map_id : ∀ (I : BiInterval) x, map (BiInterval.Emb.id I) x = x
  /-- Composites go to composites. -/
  map_comp : ∀ {I J K : BiInterval} (g : BiInterval.Emb J K) (f : BiInterval.Emb I J) x,
    map (g.comp f) x = map g (map f x)
  /-- Composites of white embeddings. -/
  white_comp : ∀ {K L : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb L I)
    (f : Interval.Emb K L) x, white (g.comp f) x = white g (A.map f x)
  /-- Composites of black embeddings. -/
  black_comp : ∀ {K L : Interval} {I : BiInterval} (g : BiInterval.BlackEmb L I)
    (f : Interval.Emb K L) x, black (g.comp f) x = black g (B.map f x)
  /-- White intervals carried along an embedding. -/
  map_white : ∀ {K : Interval} {I J : BiInterval} (f : BiInterval.Emb I J)
    (g : BiInterval.WhiteEmb K I) x, white (f.compWhite g) x = map f (white g x)
  /-- Black intervals carried along an embedding. -/
  map_black : ∀ {K : Interval} {I J : BiInterval} (f : BiInterval.Emb I J)
    (g : BiInterval.BlackEmb K I) x, black (f.compBlack g) x = map f (black g x)

namespace BiInterval

/-- The white interval `[lo, m]` at the left end of `I`. -/
def initialWhite (I : BiInterval) {m : ℝ} (h : I.lo < m) (h' : m < 0) :
    WhiteEmb (I.toInterval.initial h) I :=
  ⟨Interval.Emb.incl (le_refl I.lo) (h'.le.trans I.hi_pos.le), fun x => x.2.2.trans_lt h'⟩

/-- The black interval `[m, hi]` at the right end of `I`. -/
def finalBlack (I : BiInterval) {m : ℝ} (h : 0 < m) (h' : m < I.hi) :
    BlackEmb (I.toInterval.final h') I :=
  ⟨Interval.Emb.incl (I.lo_neg.le.trans h.le) (le_refl I.hi), fun x => h.trans_le x.2.1⟩

end BiInterval

namespace BicolouredNet

variable {A B : Net} (D : BicolouredNet A B)

/-- The axioms of a defect, for a functor that is isotonic: subintervals with disjoint interiors
have commuting algebras; two subintervals that cover generate; and, for a white or black interval
sharing an end with a genuinely bicoloured interval `I`, the left and right actions on the standard
form of `D(I)` extend to the interval glued from it and its mirror image at that end. These are the
axioms of the source for any two subintervals, both orientations and every standard form
(`ConformalNet.BicolouredNet.isDefect_iff`). Inner covariance is an axiom of the two nets and
follows from it for a defect (`ConformalNet.BicolouredNet.IsDefect.innerCovariance`).

Convention: isotony (Definition 1.7, (i)) is in `BicolouredNet`: injectivity between genuinely bicoloured intervals only, so maps of white and of black ones may have kernels; separability, standing there, is not asked; the vacuum axiom is for intervals oriented as their coordinate and implies it for the others; such kernels occur in the evaluation defect of a direct sum of nets; white and black subintervals avoid the colour change, so no two cover.

Isotony is asked of the genuinely bicoloured intervals, as in the source. On white intervals its own
counit from `A ⊗ Aᵒᵖ` to the trivial net, for a finite net `A`, is injective only if `A` is
irreducible (`ConformalNet.Net.IsEvaluation.isDefect_and_injective_white_iff`). Every defect
between finite conformal nets is a fully isotonic one between summands of them
(`FieldTheoryResults.ConformalNets.Defect.exists_isFullyIsotonic_toSummands`).

See more: bdh-conformal-nets-iv p.8
See more: standard notion (Bartels, Douglas, Henriques, Conformal nets III, Definition 1.7)
See more: bdh-conformal-nets-v p.32 -/
structure IsDefect : Prop where
  /-- Locality of a bicoloured and a white interval. -/
  locality_white : ∀ {I J : BiInterval} {K : Interval} (f : BiInterval.Emb I J)
    (g : BiInterval.WhiteEmb K J), Disjoint (interior f.toEmb.range) (interior g.toEmb.range) →
      ∀ x y, D.map f x * D.white g y = D.white g y * D.map f x
  /-- Locality of a bicoloured and a black interval. -/
  locality_black : ∀ {I J : BiInterval} {K : Interval} (f : BiInterval.Emb I J)
    (g : BiInterval.BlackEmb K J), Disjoint (interior f.toEmb.range) (interior g.toEmb.range) →
      ∀ x y, D.map f x * D.black g y = D.black g y * D.map f x
  /-- Locality of two white intervals. -/
  locality_white_white : ∀ {K L : Interval} {J : BiInterval} (f : BiInterval.WhiteEmb K J)
    (g : BiInterval.WhiteEmb L J), Disjoint (interior f.toEmb.range) (interior g.toEmb.range) →
      ∀ x y, D.white f x * D.white g y = D.white g y * D.white f x
  /-- Locality of two black intervals. -/
  locality_black_black : ∀ {K L : Interval} {J : BiInterval} (f : BiInterval.BlackEmb K J)
    (g : BiInterval.BlackEmb L J), Disjoint (interior f.toEmb.range) (interior g.toEmb.range) →
      ∀ x y, D.black f x * D.black g y = D.black g y * D.black f x
  /-- Locality of a white and a black interval. -/
  locality_white_black : ∀ {K L : Interval} {J : BiInterval} (f : BiInterval.WhiteEmb K J)
    (g : BiInterval.BlackEmb L J) x y, D.white f x * D.black g y = D.black g y * D.white f x
  /-- Strong additivity for two bicoloured intervals. -/
  additivity : ∀ {I J K : BiInterval} (f : BiInterval.Emb I K) (g : BiInterval.Emb J K),
    f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier →
      (D.alg K).alg.IsGeneratedBy
        (Set.range (fun x => (D.map f x).1) ∪ Set.range fun y => (D.map g y).1)
  /-- Strong additivity for a bicoloured and a white interval. -/
  additivity_white : ∀ {I K : BiInterval} {L : Interval} (f : BiInterval.Emb I K)
    (g : BiInterval.WhiteEmb L K), f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier →
      (D.alg K).alg.IsGeneratedBy
        (Set.range (fun x => (D.map f x).1) ∪ Set.range fun y => (D.white g y).1)
  /-- Strong additivity for a bicoloured and a black interval. -/
  additivity_black : ∀ {I K : BiInterval} {L : Interval} (f : BiInterval.Emb I K)
    (g : BiInterval.BlackEmb L K), f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier →
      (D.alg K).alg.IsGeneratedBy
        (Set.range (fun x => (D.map f x).1) ∪ Set.range fun y => (D.black g y).1)
  /-- The vacuum sector axiom at a white end. -/
  vacuumSectorLo : ∀ (I : BiInterval) {m : ℝ} (h : I.lo < m) (h' : m < 0), I.positive →
    A.ExtendsToDouble (D.alg I) (D.white (I.initialWhite h h'))
      (Interval.Emb.incl (J := (I.toInterval.initial h).doubleLo)
        (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
      (I.toInterval.initial h).reflectLo
  /-- The vacuum sector axiom at a black end. -/
  vacuumSectorHi : ∀ (I : BiInterval) {m : ℝ} (h : 0 < m) (h' : m < I.hi), I.positive →
    B.ExtendsToDouble (D.alg I) (D.black (I.finalBlack h h'))
      (Interval.Emb.incl (J := (I.toInterval.final h').doubleHi) (le_refl m)
        (by simp only [Interval.doubleHi, Interval.final]; linarith))
      (I.toInterval.final h').reflectHi

/-- An isomorphism of defects over two fixed nets: a natural isomorphism whose restrictions to the
nets are the identities, given by isomorphisms of the algebras of genuinely bicoloured intervals
compatible with all three kinds of maps. These are exactly the natural isomorphisms, by
homomorphisms, of the functors on all bicoloured intervals that are the identity on the white and on
the black ones (`ConformalNet.BicolouredNet.existsUnique_iso_iff`). The isomorphisms over any
isomorphisms `α` and `β` of the two nets are these ones to the target carried back along `α` and
`β`: `Supplements.exists_defectIsoOver_iff_exists_iso`.

See more: bdh-conformal-nets-iv p.8
See more: bdh-conformal-nets-v p.33
Convention: these are the natural isomorphisms in one fibre of the source's fibration `s × t`, those restricting to the identities of `A` and of `B`; isomorphisms over other isomorphisms of the nets are `FieldTheoryResults.ConformalNets.DefectIsoOver`: each is one of these to the target carried back along them. -/
structure Iso (D E : BicolouredNet A B) where
  /-- The isomorphism on one interval. -/
  hom : ∀ I : BiInterval, NormalStarAlgHom (D.alg I).alg (E.alg I).alg
  /-- It is bijective. -/
  bijective : ∀ I, Function.Bijective (hom I).toStarAlgHom
  /-- It is natural in bicoloured intervals. -/
  natural : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x,
    hom J (D.map f x) = E.map f (hom I x)
  /-- It is the identity on white intervals. -/
  natural_white : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) x,
    hom I (D.white g x) = E.white g x
  /-- It is the identity on black intervals. -/
  natural_black : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) x,
    hom I (D.black g x) = E.black g x

end BicolouredNet

namespace BiInterval

/-- The sign of the coordinate against the orientation. -/
def sign (I : BiInterval) : ℝ := if I.positive then 1 else -1

theorem sign_mul_sign (I : BiInterval) : I.sign * I.sign = 1 := by
  cases h : I.positive <;> simp [sign, h]

theorem sign_mul_sign_mul (I : BiInterval) (t : ℝ) : I.sign * (I.sign * t) = t := by
  rw [← mul_assoc, sign_mul_sign, one_mul]

/-- The interval underlying a bicoloured interval, with the colours forgotten, written as a
segment with the usual orientation. -/
def oriented (I : BiInterval) : Interval where
  lo := if I.positive then I.lo else -I.hi
  hi := if I.positive then I.hi else -I.lo
  lt := by cases I.positive <;> simp [I.lt]

theorem sign_mul_mem_oriented {I : BiInterval} {x : ℝ} (hx : x ∈ I.toInterval.carrier) :
    I.sign * x ∈ I.oriented.carrier := by
  obtain ⟨h₁, h₂⟩ := hx
  cases h : I.positive <;> simp [sign, oriented, Interval.carrier, h, h₁, h₂]

theorem sign_mul_mem_of_oriented {I : BiInterval} {x : ℝ} (hx : x ∈ I.oriented.carrier) :
    I.sign * x ∈ I.toInterval.carrier := by
  obtain ⟨h₁, h₂⟩ := hx
  cases h : I.positive <;> simp [oriented, h] at h₁ h₂ <;>
    simp [sign, Interval.carrier, h] <;> constructor <;> linarith

/-- The passage to the oriented segment. -/
def toOriented (I : BiInterval) : Interval.Emb I.toInterval I.oriented :=
  ⟨fun x => ⟨I.sign * x, sign_mul_mem_oriented x.2⟩, fun t => I.sign * t,
    contDiff_const.mul contDiff_id, fun x => ⟨rfl, by
      simp [left_ne_zero_of_mul_eq_one I.sign_mul_sign]⟩⟩

/-- The passage back from the oriented segment. -/
def ofOriented (I : BiInterval) : Interval.Emb I.oriented I.toInterval :=
  ⟨fun x => ⟨I.sign * x, sign_mul_mem_of_oriented x.2⟩, fun t => I.sign * t,
    contDiff_const.mul contDiff_id, fun x => ⟨rfl, by
      simp [left_ne_zero_of_mul_eq_one I.sign_mul_sign]⟩⟩

theorem isPreserving_toOriented (I : BiInterval) :
    I.toOriented.IsPreserving ↔ I.positive = true := by
  cases h : I.positive
  · refine iff_of_false ((Interval.Emb.not_isPreserving_iff _).2 fun a b hab => ?_) (by simp)
    show I.sign * (b : ℝ) < I.sign * a
    simpa [sign, h] using hab
  · refine iff_of_true (fun a b hab => ?_) rfl
    show I.sign * (a : ℝ) < I.sign * b
    simpa [sign, h] using hab

theorem isPreserving_ofOriented (I : BiInterval) :
    I.ofOriented.IsPreserving ↔ I.positive = true := by
  cases h : I.positive
  · refine iff_of_false ((Interval.Emb.not_isPreserving_iff _).2 fun a b hab => ?_) (by simp)
    show I.sign * (b : ℝ) < I.sign * a
    simpa [sign, h] using hab
  · refine iff_of_true (fun a b hab => ?_) rfl
    show I.sign * (a : ℝ) < I.sign * b
    simpa [sign, h] using hab

/-- Going to the oriented segment and back is the identity. -/
theorem ofOriented_comp_toOriented (I : BiInterval) :
    I.ofOriented.comp I.toOriented = Interval.Emb.id I.toInterval :=
  Interval.Emb.ext (funext fun t => Subtype.ext (I.sign_mul_sign_mul t))

/-- An embedding of bicoloured intervals, read between the oriented segments. -/
def Emb.oriented {I J : BiInterval} (f : Emb I J) : Interval.Emb I.oriented J.oriented :=
  J.toOriented.comp (f.toEmb.comp I.ofOriented)

/-- Reading between oriented segments respects composition. -/
theorem Emb.oriented_comp {I J K : BiInterval} (g : Emb J K) (f : Emb I J) :
    (g.comp f).oriented = g.oriented.comp f.oriented := by
  refine Interval.Emb.ext (funext fun t => Subtype.ext ?_)
  show K.sign * (g.toFun (f.toFun (I.ofOriented t)) : ℝ) =
    K.sign * (g.toFun ((J.ofOriented.comp J.toOriented) (f.toFun (I.ofOriented t))) : ℝ)
  rw [ofOriented_comp_toOriented]
  rfl

/-- An interval carried along an embedding, read between oriented segments. -/
theorem Emb.oriented_comp_toOriented {K : Interval} {I J : BiInterval} (f : Emb I J)
    (g : Interval.Emb K I.toInterval) :
    J.toOriented.comp (f.toEmb.comp g) = f.oriented.comp (I.toOriented.comp g) := by
  refine Interval.Emb.ext (funext fun t => Subtype.ext ?_)
  show J.sign * (f.toFun (g t) : ℝ) =
    J.sign * (f.toFun ((I.ofOriented.comp I.toOriented) (g t)) : ℝ)
  rw [ofOriented_comp_toOriented]
  rfl

theorem Emb.isPreserving_oriented {I J : BiInterval} (f : Emb I J) :
    f.oriented.IsPreserving ↔ f.IsPreserving := by
  rw [Emb.oriented, Interval.Emb.isPreserving_comp, Interval.Emb.isPreserving_comp,
    isPreserving_toOriented, isPreserving_ofOriented, Emb.IsPreserving,
    iff_true_intro (show f.toEmb.IsPreserving from f.strictMono)]
  cases I.positive <;> cases J.positive <;> simp

theorem isPreserving_toOriented_comp {K : Interval} {I : BiInterval}
    (g : Interval.Emb K I.toInterval) :
    (I.toOriented.comp g).IsPreserving ↔ (g.IsPreserving ↔ I.positive = true) := by
  rw [Interval.Emb.isPreserving_comp, isPreserving_toOriented]
  exact Iff.comm

end BiInterval

namespace BicolouredNet

/-- The identity defect of a net: its value on a bicoloured interval with the colours forgotten. As
a functor on bicoloured intervals it is the net after the functor that forgets the colours
(`ConformalNet.BicolouredNet.functor_identity_eq_forget`).

See more: bdh-conformal-nets-iv p.11
See more: bdh-conformal-nets-iv p.12
See more: standard notion (Bartels, Douglas, Henriques, Conformal nets III, Example 1.8) -/
def identity (A : Net) : BicolouredNet A A where
  alg I := A.alg I.oriented
  map f := A.map f.oriented
  white {_ I} g := A.map (I.toOriented.comp g.toEmb)
  black {_ I} g := A.map (I.toOriented.comp g.toEmb)
  map_oriented f := by
    rw [← BiInterval.Emb.isPreserving_oriented f]
    exact A.isOrientedHom _
  white_oriented g := by
    rw [show g.IsPreserving ↔ _ from (BiInterval.isPreserving_toOriented_comp g.toEmb).symm]
    exact A.isOrientedHom _
  black_oriented g := by
    rw [show g.IsPreserving ↔ _ from (BiInterval.isPreserving_toOriented_comp g.toEmb).symm]
    exact A.isOrientedHom _
  map_injective f := A.map_injective _
  map_id I x := by
    rw [show (BiInterval.Emb.id I).oriented = Interval.Emb.id I.oriented from
      Interval.Emb.ext (funext fun t => Subtype.ext (I.sign_mul_sign_mul t))]
    exact A.map_id _ x
  map_comp g f x := by
    rw [BiInterval.Emb.oriented_comp]
    exact A.map_comp _ _ x
  white_comp {_ _ I} g f x := A.map_comp (I.toOriented.comp g.toEmb) f x
  black_comp {_ _ I} g f x := A.map_comp (I.toOriented.comp g.toEmb) f x
  map_white {_ I J} f g x := by
    show A.map (J.toOriented.comp (f.toEmb.comp g.toEmb)) x = _
    rw [BiInterval.Emb.oriented_comp_toOriented]
    exact A.map_comp _ _ x
  map_black {_ I J} f g x := by
    show A.map (J.toOriented.comp (f.toEmb.comp g.toEmb)) x = _
    rw [BiInterval.Emb.oriented_comp_toOriented]
    exact A.map_comp _ _ x

end BicolouredNet

end ConformalNet

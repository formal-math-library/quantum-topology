import Canon.Lemmas.Bicategory.GradedWords.Dimension
import Canon.Lemmas.Bicategory.GradedWords.Pauli.Planar
import Canon.Lemmas.Bicategory.Presemisimple.Unfold

/-!
# The simple objects of the 2-category of words with two Pauli involutions

Over a field of characteristic zero and a finite group of degrees every object is simple.  Two
objects are equivalent when their scalar is `1`, that is, when they lie in one component and their
classes have the same parity.  So each component has two classes of simple objects, and the
2-category has four.

## Main results

* `GradedWords.isStandardFamily_lineWord`: the lines span the category of words.
* `GradedWords.Pauli.isPresemisimple`, `GradedWords.Pauli.isFiniteSemisimpleCategory`: the
  2-category is presemisimple, with finite semisimple categories of 1-morphisms.
* `GradedWords.Pauli.isSimple`: every object is simple.
* `GradedWords.Pauli.numSimpleClassesInComponent_eq`: each component has two classes of simple
  objects.
-/

universe u v

open CategoryTheory Bicategory Limits

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The lines form a standard family of the category of words. -/
theorem isStandardFamily_lineWord :
    IsStandardFamily k (fun g : G => (GradedWords.line g : Word G k)) where
  id_ne_zero g :=
    have := simple_line (k := k) g
    id_nonzero _
  exists_eq_smul_id g φ := exists_eq_smul_id_of_Ix_eq_singleton (Ix_line g) φ
  eq_zero_of_ne {g g'} hne φ := by
    apply hom_ext_valid
    intro b hb b' hb'
    rw [mem_Ix_line] at hb hb'
    subst hb hb'
    rw [zero_toFun]
    by_contra hc
    exact hne (by simpa using (φ.supp _ _ hc).2.2)
  exists_decomposition X := by
    refine IsStandardFamily.exists_decomposition_of_fintype
      (S := fun g : G => (GradedWords.line g : Word G k))
      (fun x : ↥(Ix X.letters) => deg x.1) (fun x => incl X x.1) (fun x => proj X x.1)
      (fun x => incl_comp_proj_self X x.2)
      (fun a a' ha => incl_comp_proj_of_ne X fun h => ha (Subtype.ext h)) ?_
    rw [← sum_proj_comp_incl X]
    exact Finset.sum_coe_sort (Ix X.letters) fun x => proj X x ≫ incl X x

namespace Pauli

/-- The possible scalars. -/
theorem signInt_cases : ∀ d : ZMod 8 × ZMod 2,
    signInt d = 1 ∨ signInt d = -1 ∨ signInt d = 0 := by
  decide

/-- The scalar of a 1-morphism is `1`, `-1` or `0`. -/
theorem sign_cases (d : ZMod 8 × ZMod 2) : sign k d = 1 ∨ sign k d = -1 ∨ sign k d = 0 := by
  rcases signInt_cases d with h | h | h <;> simp [sign, h]

/-- The Kronecker product of two multiples of identities. -/
theorem tensorHom_smul_id (r r' : k) (l l' : Word G k) :
    tensorHom (r • 𝟙 l) (r' • 𝟙 l') = (r * r') • 𝟙 (l.append l') := by
  rw [← tensorHom_id_id]
  apply GradedWords.hom_ext
  funext u w
  simp only [tensorHom_toFun, smul_toFun]
  ring

/-- A line with two signs, as an object with two involutions that commute. -/
abbrev signLine {A X : Pauli G k} (h : sign k (X.as - A.as) = 1) (g : G) (s t : Bool) :
    A ⟶ X where
  X := GradedWords.line g
  fst := (InvolutionPair.boolSign s : k) • 𝟙 _
  snd := (InvolutionPair.boolSign t : k) • 𝟙 _
  fst_sq := (InvolutionPair.line (k := k) (GradedWords.line g : Word G k) s t).fst_sq
  snd_sq := (InvolutionPair.line (k := k) (GradedWords.line g : Word G k) s t).snd_sq
  comm := by
    rw [h]
    exact (InvolutionPair.line (k := k) (GradedWords.line g : Word G k) s t).comm

variable [CharZero k]

/-- The lines with two signs form a standard family of the category of 1-morphisms between two
objects of scalar `1`. -/
theorem isStandardFamily_signLine [Countable G] {A X : Pauli G k}
    (h : sign k (X.as - A.as) = 1) :
    IsStandardFamily k (fun p : G × Bool × Bool => signLine h p.1 p.2.1 p.2.2) := by
  have key : ∀ (ε : k) (hε : ε = 1), IsStandardFamily k (fun p : G × Bool × Bool =>
      (⟨GradedWords.line p.1, (InvolutionPair.boolSign p.2.1 : k) • 𝟙 _,
        (InvolutionPair.boolSign p.2.2 : k) • 𝟙 _,
        (InvolutionPair.line (k := k) (GradedWords.line p.1 : Word G k) p.2.1 p.2.2).fst_sq,
        (InvolutionPair.line (k := k) (GradedWords.line p.1 : Word G k) p.2.1 p.2.2).snd_sq,
        hε.symm ▸ (InvolutionPair.line (k := k) (GradedWords.line p.1 : Word G k)
          p.2.1 p.2.2).comm⟩ : InvolutionPair (Word G k) ε)) := by
    intro ε hε
    subst hε
    exact InvolutionPair.isStandardFamily_line isStandardFamily_lineWord two_ne_zero
  exact key _ h

variable [Finite G]

/-- Each category of 1-morphisms has a finite standard family. -/
theorem exists_isStandardFamily (A X : Pauli G k) :
    ∃ (ι : Type u) (_ : Finite ι) (S : ι → (A ⟶ X)), IsStandardFamily k S := by
  have key : ∀ ε : k, ε = 1 ∨ ε = -1 ∨ ε = 0 → ∃ (ι : Type u) (_ : Finite ι)
      (S : ι → InvolutionPair (Word G k) ε), IsStandardFamily k S := by
    rintro ε (rfl | rfl | rfl)
    · exact ⟨G × Bool × Bool, inferInstance, _,
        InvolutionPair.isStandardFamily_line isStandardFamily_lineWord two_ne_zero⟩
    · have : HasBinaryBiproducts (Word G k) := hasBinaryBiproducts_of_finite_biproducts _
      exact ⟨G, inferInstance, _,
        InvolutionPair.isStandardFamily_double isStandardFamily_lineWord two_ne_zero⟩
    · exact ⟨PEmpty.{u + 1}, inferInstance, _, InvolutionPair.isStandardFamily_zero⟩
  exact key _ (sign_cases _)

/-- The categories of 1-morphisms are semisimple. -/
theorem isSemisimpleCategory (A X : Pauli G k) : IsSemisimpleCategory (A ⟶ X) := by
  obtain ⟨ι, _, S, hS⟩ := exists_isStandardFamily A X
  exact
    { toIsPresemisimple := hS.isPresemisimple
      toHasFiniteBiproducts :=
        inferInstanceAs (HasFiniteBiproducts
          (InvolutionPair (Word G k) (sign k (X.as - A.as))))
      toIsIdempotentComplete :=
        inferInstanceAs (IsIdempotentComplete
          (InvolutionPair (Word G k) (sign k (X.as - A.as)))) }

/-- The categories of 1-morphisms are finite semisimple. -/
theorem isFiniteSemisimpleCategory (A X : Pauli G k) : IsFiniteSemisimpleCategory (A ⟶ X) k := by
  obtain ⟨ι, _, S, hS⟩ := exists_isStandardFamily A X
  exact
    { toIsSemisimpleCategory := isSemisimpleCategory A X
      finiteDimensional_hom := fun V W => InvolutionPair.finiteDimensional_hom V W
      finite_simpleClasses := by
        have hex : ∀ q : {q : Quotient (isIsomorphicSetoid (A ⟶ X)) // Simple q.out},
            ∃ i, Nonempty (q.1.out ≅ S i) := fun q =>
          have := q.2
          hS.exists_iso_of_simple _
        choose φ hφ using hex
        refine Finite.of_injective φ fun a b hab => Subtype.ext ?_
        rw [← Quotient.out_eq a.1, ← Quotient.out_eq b.1]
        exact Quotient.sound
          ⟨(hφ a).some ≪≫ eqToIso (congrArg S hab) ≪≫ (hφ b).some.symm⟩ }

omit [CharZero k] [Finite G] in
/-- The 2-category is linear. -/
theorem locallyLinear : LocallyLinear k (Pauli G k) where
  homFinite _ _ := ⟨fun V W => InvolutionPair.finiteDimensional_hom V W⟩
  whiskerLeft_add f _ _ η θ := whiskerLeft_add f η θ
  whiskerLeft_smul f _ _ r η := whiskerLeft_smul f r η
  add_whiskerRight η θ h := add_whiskerRight η θ h
  smul_whiskerRight r η h := smul_whiskerRight r η h

/-- The 2-category is locally additive. -/
theorem isLocallyAdditive : IsLocallyAdditive (Pauli G k) where
  homBiproducts A X := (isSemisimpleCategory A X).toHasFiniteBiproducts
  whiskerLeft_add f _ _ η θ := whiskerLeft_add f η θ
  add_whiskerRight η θ h := add_whiskerRight η θ h

omit [CharZero k] [Finite G] in
/-- The identity of an identity 1-morphism is not zero. -/
theorem id_id_ne_zero (x : Pauli G k) : 𝟙 (𝟙 x) ≠ 0 := fun h =>
  have := simple_nil (G := G) (k := k)
  id_nonzero (Word.nil : Word G k) (congrArg InvolutionPair.Hom.hom h)

omit [CharZero k] [Finite G] in
/-- The endomorphisms of an identity 1-morphism are the scalars. -/
theorem exists_eq_smul_id_id {x : Pauli G k} (φ : 𝟙 x ⟶ 𝟙 x) : ∃ c : k, φ = c • 𝟙 (𝟙 x) :=
  ⟨_, InvolutionPair.hom_ext (eq_trace_smul_id φ.hom)⟩

/-- The identity 1-morphisms are simple. -/
theorem simple_id (x : Pauli G k) : Simple (𝟙 x) := by
  obtain ⟨ι, _, S, hS⟩ := exists_isStandardFamily x x
  obtain ⟨i, ⟨e⟩⟩ := hS.exists_iso_of_scalar (id_id_ne_zero x) exists_eq_smul_id_id
  have := hS.simple i
  exact Simple.of_iso e

/-- The 1-endomorphism by the character `(-1, 1)`. -/
abbrev twist (A : Pauli G k) : A ⟶ A where
  X := Word.nil
  fst := (-1 : k) • 𝟙 _
  snd := 𝟙 _
  fst_sq := by rw [Linear.smul_comp, Category.id_comp, smul_smul]; simp
  snd_sq := Category.comp_id _
  comm := by rw [sign_sub_self, one_smul, Category.id_comp, Category.comp_id]

omit [Finite G] in
/-- The twist is not isomorphic to the identity. -/
theorem isEmpty_twist_iso_id (A : Pauli G k) : IsEmpty (twist A ≅ 𝟙 A) := by
  refine ⟨fun e => ?_⟩
  have h := InvolutionPair.eq_of_fst_eq_smul (r := (-1 : k)) (r' := 1) (V := twist A) (W := 𝟙 A)
    rfl (one_smul k _).symm ?_ e
  · norm_num at h
  · have := simple_nil (G := G) (k := k)
    exact id_nonzero (Word.nil : Word G k)

omit [CharZero k] [Finite G] in
/-- Composed with a 1-morphism of scalar `-1`, the twist is the identity: the second involution
intertwines the two. -/
theorem nonempty_twist_comp_iso {A X : Pauli G k} (V : A ⟶ X)
    (h : sign k (X.as - A.as) = -1) : Nonempty (twist A ≫ V ≅ 𝟙 A ≫ V) := by
  let e : (Word.nil : Word G k).append V.X ≅ (Word.nil : Word G k).append V.X :=
    ⟨tensorHom (𝟙 _) V.snd, tensorHom (𝟙 _) V.snd,
      by rw [tensorHom_comp, Category.id_comp, V.snd_sq, tensorHom_id_id],
      by rw [tensorHom_comp, Category.id_comp, V.snd_sq, tensorHom_id_id]⟩
  refine ⟨InvolutionPair.isoMk e ?_ ?_⟩
  · change tensorHom ((-1 : k) • 𝟙 _) V.fst ≫ tensorHom (𝟙 _) V.snd =
      tensorHom (𝟙 _) V.snd ≫ tensorHom (𝟙 _) V.fst
    have hc : V.fst ≫ V.snd = (-1 : k) • (V.snd ≫ V.fst) :=
      V.comm.trans (congrArg (fun r : k => r • (V.snd ≫ V.fst)) h)
    rw [tensorHom_comp, tensorHom_comp, Category.comp_id, Category.id_comp, hc]
    apply GradedWords.hom_ext
    funext u w
    simp [tensorHom_toFun]
  · change tensorHom (𝟙 _) V.snd ≫ tensorHom (𝟙 _) V.snd =
      tensorHom (𝟙 _) V.snd ≫ tensorHom (𝟙 _) V.snd
    rfl

omit [CharZero k] [Finite G] in
/-- Between different components the 1-morphisms are zero. -/
theorem isZero_of_sign_eq_zero {A X : Pauli G k} (V : A ⟶ X)
    (h : sign k (X.as - A.as) = 0) : IsZero V :=
  (IsZero.iff_id_eq_zero _).2 (InvolutionPair.hom_ext (InvolutionPair.id_eq_zero_of_eq_zero h V))

omit [CharZero k] [Finite G] in
/-- A composite with a zero 1-morphism on the right is zero. -/
theorem isZero_comp {A X Y : Pauli G k} (W : A ⟶ X) {V : X ⟶ Y} (hV : IsZero V) :
    IsZero (W ≫ V) := by
  rw [IsZero.iff_id_eq_zero] at hV ⊢
  rw [← whiskerLeft_id, hV, ← zero_smul k (𝟙 V), whiskerLeft_smul, zero_smul]

omit [CharZero k] [Finite G] in
/-- The line of degree `0` with signs `1` composed with the line of a degree and the line of the
opposite degree with the same signs: the identity. -/
theorem nonempty_signLine_comp_iso {A X : Pauli G k} (h : sign k (X.as - A.as) = 1)
    (h' : sign k (A.as - X.as) = 1) (g : G) (s t : Bool) :
    Nonempty (signLine h g s t ≫ signLine h' (-g) s t ≅ 𝟙 A) := by
  have e : (GradedWords.line g : Word G k).append (GradedWords.line (-g)) ≅ Word.nil :=
    isoOfIxEqSingleton (Ix_append_eq_singleton (Ix_line g) (Ix_line (-g))) Ix_nil_eq (by simp)
  refine ⟨InvolutionPair.isoMk e ?_ ?_⟩
  · change tensorHom ((InvolutionPair.boolSign s : k) • 𝟙 (GradedWords.line g))
      ((InvolutionPair.boolSign s : k) • 𝟙 (GradedWords.line (-g))) ≫ e.hom = e.hom ≫ 𝟙 _
    rw [tensorHom_smul_id, InvolutionPair.boolSign_mul_self, one_smul, Category.comp_id]
    exact Category.id_comp _
  · change tensorHom ((InvolutionPair.boolSign t : k) • 𝟙 (GradedWords.line g))
      ((InvolutionPair.boolSign t : k) • 𝟙 (GradedWords.line (-g))) ≫ e.hom = e.hom ≫ 𝟙 _
    rw [tensorHom_smul_id, InvolutionPair.boolSign_mul_self, one_smul, Category.comp_id]
    exact Category.id_comp _

/-- Every object is simple. -/
theorem isSimple (X : Pauli G k) : IsSimple X := by
  refine ⟨fun ⟨e⟩ => id_id_ne_zero X (e.functor.map_injective (Subsingleton.elim _ _)),
    fun A V hV => Or.inr ?_⟩
  obtain ⟨hfull, hfaith⟩ := hV A
  rcases sign_cases (k := k) (X.as - A.as) with h | h | h
  · have h' : sign k (A.as - X.as) = 1 := by rw [← neg_sub X.as A.as, sign_neg, h]
    have hscalar : ∀ φ : V ⟶ V, ∃ c : k, φ = c • 𝟙 V := fun φ => by
      obtain ⟨ψ, hψ⟩ := (postcomp A V).map_surjective (X := 𝟙 A) (Y := 𝟙 A)
        ((λ_ V).hom ≫ φ ≫ (λ_ V).inv)
      obtain ⟨c, rfl⟩ := exists_eq_smul_id_id ψ
      refine ⟨c, ?_⟩
      change (c • 𝟙 (𝟙 A)) ▷ V = _ at hψ
      rw [smul_whiskerRight, id_whiskerRight] at hψ
      calc φ = (λ_ V).inv ≫ ((λ_ V).hom ≫ φ ≫ (λ_ V).inv) ≫ (λ_ V).hom := by simp
        _ = (λ_ V).inv ≫ (c • 𝟙 (𝟙 A ≫ V)) ≫ (λ_ V).hom :=
          congrArg (fun z => (λ_ V).inv ≫ z ≫ (λ_ V).hom) hψ.symm
        _ = _ := by
          rw [Linear.smul_comp, Linear.comp_smul]
          exact congrArg (c • ·) ((congrArg ((λ_ V).inv ≫ ·) (Category.id_comp _)).trans
            (Iso.inv_hom_id _))
    have h0 : 𝟙 V ≠ 0 := fun h0 => id_id_ne_zero A ((postcomp A V).map_injective
      ((isZero_comp (𝟙 A) ((IsZero.iff_id_eq_zero V).2 h0)).eq_of_src _ _))
    obtain ⟨⟨g, s, t⟩, ⟨eV⟩⟩ :=
      (isStandardFamily_signLine h).exists_iso_of_scalar h0 hscalar
    obtain ⟨e₁⟩ := nonempty_signLine_comp_iso h h' g s t
    obtain ⟨e₂⟩ := nonempty_signLine_comp_iso h' h (-g) s t
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e₁.symm
      (eqToIso (by rw [neg_neg]) ≪≫ e₂), ⟨eV.symm⟩⟩
  · obtain ⟨e⟩ := nonempty_twist_comp_iso V h
    exact ((isEmpty_twist_iso_id A).false ((postcomp A V).preimageIso e)).elim
  · exact absurd ((postcomp A V).map_injective
      ((isZero_comp (𝟙 A) (isZero_of_sign_eq_zero V h)).eq_of_src _ _)) (id_id_ne_zero A)

omit [CharZero k] [Finite G] in
/-- Objects of scalar `1` are equivalent. -/
theorem nonempty_equivalence {A X : Pauli G k} (h : sign k (X.as - A.as) = 1) :
    Nonempty (Bicategory.Equivalence A X) := by
  have h' : sign k (A.as - X.as) = 1 := by rw [← neg_sub X.as A.as, sign_neg, h]
  obtain ⟨e₁⟩ := nonempty_signLine_comp_iso h h' (0 : G) true true
  obtain ⟨e₂⟩ := nonempty_signLine_comp_iso h' h (-0 : G) true true
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e₁.symm
    (eqToIso (by rw [neg_neg]) ≪≫ e₂)⟩

omit [Finite G] in
/-- Objects of scalar `-1` are not equivalent. -/
theorem isEmpty_equivalence {A X : Pauli G k} (h : sign k (X.as - A.as) = -1) :
    IsEmpty (Bicategory.Equivalence A X) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨i⟩ := nonempty_twist_comp_iso e.hom h
  exact (isEmpty_twist_iso_id A).false ((ρ_ (twist A)).symm ≪≫
    whiskerLeftIso (twist A) e.unit ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i e.inv ≪≫
      whiskerRightIso (λ_ e.hom) e.inv ≪≫ e.unit.symm)

/-- The 2-category is presemisimple. -/
theorem isPresemisimple :
    letI := locallyLinear (G := G) (k := k)
    Presemisimple k (Pauli G k) :=
  letI := locallyLinear (G := G) (k := k)
  haveI := isLocallyAdditive (G := G) (k := k)
  Presemisimple.mk_of_isLocallySemisimple { isSemisimpleCategory := isSemisimpleCategory }
    (fun f => IsLeftAdjoint.mk (adjunction 1 f))
    (fun f => by
      have := IsRightAdjoint.mk (adjunction (1 : AddChar (ZMod 8 × ZMod 2) k) (dual f))
      rwa [dual_dual] at this)
    (fun X => exists_isDirectSum_of_isSimple (isSimple X))
    (fun _ => simple_id _)

omit [CharZero k] [Finite G] in
/-- The simple objects fall into finitely many classes. -/
theorem finite_simple : Finite (Quot fun X Y : {X : Pauli G k // IsSimple X} =>
    Nonempty (Bicategory.Equivalence X.1 Y.1)) :=
  have : Finite (Pauli G k) := Finite.of_injective Pauli.as fun _ _ => Pauli.ext
  Finite.of_surjective _ Quot.mk_surjective

/-- An object of the other parity in the same component has scalar `-1`. -/
theorem signInt_one_zero : signInt ((1, 0) : ZMod 8 × ZMod 2) = -1 := by
  decide

/-- In one component, an object not of the parity of another has that of the next one. -/
theorem signInt_sub_one : ∀ d : ZMod 8 × ZMod 2,
    d.2 = 0 → signInt d = 1 ∨ signInt (d - (1, 0)) = 1 := by
  decide

/-- Each component has two classes of simple objects. -/
theorem numSimpleClassesInComponent_eq (X : {X : Pauli G k // IsSimple X}) :
    numSimpleClassesInComponent X = 2 := by
  let Y : {X : Pauli G k // IsSimple X} := ⟨⟨X.1.as + (1, 0)⟩, isSimple _⟩
  have hXY : sign k (Y.1.as - X.1.as) = -1 := by
    simp [Y, sign, signInt_one_zero]
  obtain ⟨f, hf⟩ : ∃ f : X.1 ⟶ Y.1, ¬IsZero f := by
    have key : ∀ ε : k, ε = -1 → ∃ f : InvolutionPair (Word G k) ε, ¬IsZero f := by
      rintro ε rfl
      have : HasBinaryBiproducts (Word G k) := hasBinaryBiproducts_of_finite_biproducts _
      exact ⟨InvolutionPair.double (GradedWords.line 0), fun hz =>
        (InvolutionPair.isStandardFamily_double (isStandardFamily_lineWord (G := G) (k := k))
          two_ne_zero).id_ne_zero 0 ((IsZero.iff_id_eq_zero _).1 hz)⟩
    exact key _ hXY
  refine numSimpleClassesInComponent_eq_two f hf (isEmpty_equivalence hXY) fun Z hZ => ?_
  have hcomp : Z.1.as.2 = X.1.as.2 := by
    refine congrArg (Quot.lift (fun W : {X : Pauli G k // IsSimple X} => W.1.as.2) ?_) hZ
    rintro W W' ⟨V, hV⟩
    by_contra hne
    exact hV (isZero_of_sign_eq_zero V (sign_eq_zero fun h0 =>
      hne (sub_eq_zero.1 (by simpa using h0)).symm))
  rcases signInt_sub_one (Z.1.as - X.1.as) (by simp [hcomp]) with h | h
  · exact Or.inl (nonempty_equivalence (by simp [sign, h]))
  · exact Or.inr (nonempty_equivalence (by simp [Y, sign, ← sub_sub, h]))

end Pauli

end GradedWords

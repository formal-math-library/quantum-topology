/-
Tests for cobordisms with signatures.
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor.Sanity
import Canon.Kirby.CobordismCategory.Sanity
import Canon.Kirby.HandlebodySignature.Sanity
import Canon.Kirby.SignedCobordismCategory
import Canon.Lemmas.Kirby.FluxColouring
import Canon.Lemmas.Kirby.SignatureTensor
import Canon.Lemmas.Kirby.SumOrder
import Canon.Lemmas.Kirby.TradeCalculus
import Canon.Lemmas.Kirby.TradedPair
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Tests for cobordisms with signatures

A framed unknot is told from the identity though their boundaries agree, two unknots of opposite
framings are identified with it though the handlebodies differ, and different boundaries stay
different.  The classes are those of 2-deformations and trades: a dotted unknot traded for an
undotted one gives one class, and nothing finer does.  They are also those of front boundary
equivalence with equal signatures.  Boundary connected sum is strict, adds the signatures up and
keeps the order of the summands, the braiding is not symmetric, and forgetting the signature is
monoidal and braided.  Morphisms differing by powers of a scalar form a congruence.
-/

noncomputable section

namespace Kirby.SignedCobordismCategoryTests

open CategoryTheory MonoidalCategory KirbyTangleCat HandlebodyCat KirbyDiagram

/-- The handlebody of the unknot with framing one. -/
abbrev plus : (HandlebodyCat.mk 0) ⟶ ⟨0⟩ :=
  ofDiagram (g := 0) (h := 0) (framedUnknot true)

/-- The handlebody of the unknot with framing minus one. -/
abbrev minus : (HandlebodyCat.mk 0) ⟶ ⟨0⟩ :=
  ofDiagram (g := 0) (h := 0) (framedUnknot false)

/-- Closed handlebodies have the tangle of their diagram. -/
theorem tangle_closed (T : KirbyDiagram 0 0) :
    tangle (ofDiagram (g := 0) (h := 0) T) = homMk T :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- The identity of genus zero has signature zero. -/
theorem signature_id_zero : signature (𝟙 (HandlebodyCat.mk 0)) = 0 := by
  rw [signature_ofTangle (W := 𝟙 (HandlebodyCat.mk 0)) (D := KirbyDiagram.id 0) rfl,
    signature_eq_of_exists_iff _ (0 : LinearMap.BilinForm ℝ ℝ) ⊥ fun N P => ?_]
  · exact sub_eq_zero.2 (congrArg (fun B => (posIndex B ⊥ : ℤ)) (by ext; simp))
  constructor
  · rintro ⟨G, ⟨-, -, rfl⟩, hP⟩
    exact ⟨0, fun _ => rfl, by convert hP; ext; rfl⟩
  · rintro ⟨z, -, hP⟩
    exact ⟨0, ⟨rfl, List.length_ofFn .., rfl⟩, by convert hP; ext; rfl⟩

/-- The signature of the framed unknots. -/
theorem signature_framed (p : Bool) :
    signature (ofDiagram (g := 0) (h := 0) (framedUnknot p)) = if p then 1 else -1 := by
  have h := signature_fill_framedUnknot Context.hole p
  have h₀ : (KirbyDiagram.id 0).signature = 0 :=
    (signature_ofTangle (W := 𝟙 (HandlebodyCat.mk 0)) rfl).symm.trans signature_id_zero
  simp only [Context.fill, h₀, zero_add] at h
  rw [signature_ofTangle (tangle_closed _), h]

/-- The framed unknot and the identity have the same cobordism and are different with their
signatures. -/
theorem plus_separated :
    forgetSignature.map (signedBoundaryFunctor.map plus) =
        forgetSignature.map (signedBoundaryFunctor.map (𝟙 _)) ∧
      signedBoundaryFunctor.map plus ≠ signedBoundaryFunctor.map (𝟙 _) := by
  refine ⟨(BoundaryFunctorTests.map_framedUnknot true).trans (boundaryFunctor.map_id _).symm,
    fun h => ?_⟩
  have h' := ((signedBoundaryFunctor_map_eq_iff _ _).1 h).2
  rw [signature_framed, signature_id_zero] at h'
  simp at h'

/-- Unknots of opposite framings together are the identity as a cobordism with signature. -/
theorem plus_minus :
    signedBoundaryFunctor.map (plus ≫ minus) = signedBoundaryFunctor.map (𝟙 _) := by
  refine (signedBoundaryFunctor_map_eq_iff _ _).2 ⟨?_, ?_⟩
  · rw [boundaryRel, tangle_comp, tangle_closed, tangle_closed, ← homMk_comp]
    exact .trans (.comp_congr (.blowUp true) (.blowUp false)) (.deformation (.id_comp _))
  · have h₁ := signature_fill_framedUnknot (.compAbove Context.hole (framedUnknot false)) true
    have h₂ := signature_fill_framedUnknot (.compBelow (KirbyDiagram.id 0) Context.hole) false
    have h₀ : (KirbyDiagram.id 0).signature = 0 :=
      (signature_ofTangle (W := 𝟙 (HandlebodyCat.mk 0)) rfl).symm.trans signature_id_zero
    simp only [Context.fill, (TwoDeformation.id_comp (KirbyDiagram.id 0)).signature_eq, h₀] at h₁ h₂
    rw [signature_ofTangle (W := plus ≫ minus)
      (D := (framedUnknot true).comp (framedUnknot false)) (by
        rw [tangle_comp, tangle_closed, tangle_closed, homMk_comp]), h₁, h₂, signature_id_zero]
    simp

/-- As handlebodies they are not the identity: some charge on them has a nonzero value. -/
theorem plus_minus_ne : plus ≫ minus ≠ 𝟙 _ := by
  intro h
  have e := congrArg tangle h
  rw [tangle_comp, tangle_closed, tangle_closed, ← homMk_comp] at e
  have h₁ : charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ)
      ((framedUnknot true).comp (framedUnknot false)) [] [] 1 :=
    ⟨[], 1, 0, by norm_num, (charges_framedUnknot _ true _ _ _).2 ⟨rfl, rfl, 1, by simp⟩,
      (charges_framedUnknot _ false _ _ _).2 ⟨rfl, rfl, 0, by simp⟩⟩
  have h₂ := ((Quotient.exact e : TwoDeformation _ _).charges_iff _ _ _ _).1 h₁
  exact absurd h₂.2.2 one_ne_zero

/-- Different cobordisms stay different. -/
theorem ribbon_separated :
    signedBoundaryFunctor.map ribbonHandle ≠
      signedBoundaryFunctor.map (𝟙 HandlebodyCat.one) := fun h =>
  BoundaryFunctorTests.map_ribbon_ne_id
    ((congrArg forgetSignature.map h).trans (boundaryFunctor.map_id _))

/-- Front boundary equivalence and the same signature, and nothing else, give equal morphisms. -/
theorem map_eq_iff {X Y : HandlebodyCat} (W W' : X ⟶ Y) :
    signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' ↔
      boundaryRel W W' ∧ signature W = signature W' :=
  signedBoundaryFunctor_map_eq_iff W W'

/-- Equal morphisms have the same front boundary and the same signature. -/
theorem boundarySignatureRel_of_map_eq {X Y : HandlebodyCat} {W W' : X ⟶ Y}
    (h : signedBoundaryFunctor.map W = signedBoundaryFunctor.map W') : boundarySignatureRel W W' :=
  ⟨congrArg forgetSignature.map h, ((map_eq_iff W W').1 h).2⟩

/-- Forgetting the signature gives the front boundary. -/
theorem forget_map {X Y : HandlebodyCat} (W : X ⟶ Y) :
    forgetSignature.map (signedBoundaryFunctor.map W) = boundaryFunctor.map W :=
  rfl

/-- Forgetting the signature keeps the genus. -/
theorem forget_obj : ∀ X : HandlebodyCat,
    forgetSignature.obj (signedBoundaryFunctor.obj X) = boundaryFunctor.obj X :=
  fun _ => rfl

/-- Objects are genera, and they add. -/
theorem obj_tensor :
    Function.Bijective signedBoundaryFunctor.obj ∧ ∀ g h : ℕ,
      signedBoundaryFunctor.obj (HandlebodyCat.mk g) ⊗ signedBoundaryFunctor.obj ⟨h⟩ =
        signedBoundaryFunctor.obj ⟨g + h⟩ :=
  ⟨⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h, fun Y => ⟨Y.as, rfl⟩⟩, fun _ _ => rfl⟩

/-- The braiding is that of 2-handlebodies. -/
theorem braiding_map (X Y : HandlebodyCat) :
    (β_ (signedBoundaryFunctor.obj X) (signedBoundaryFunctor.obj Y)).hom =
      signedBoundaryFunctor.map (β_ X Y).hom :=
  rfl

/-- Every object of `SignedCobordismCat` is that of one genus, and in genus zero it has a
morphism other than the identity that forgetting the signature takes to the identity. -/
theorem signedCobordismCat_finer :
    (∀ X : SignedCobordismCat, ∃! g : ℕ, signedBoundaryFunctor.obj ⟨g⟩ = X) ∧
      ∃ f : (signedBoundaryFunctor.obj ⟨0⟩ : SignedCobordismCat) ⟶ signedBoundaryFunctor.obj ⟨0⟩,
        f ≠ 𝟙 (signedBoundaryFunctor.obj ⟨0⟩) ∧
          forgetSignature.map f = 𝟙 (forgetSignature.obj (signedBoundaryFunctor.obj ⟨0⟩)) := by
  refine ⟨fun X => ?_, signedBoundaryFunctor.map plus, ?_, ?_⟩
  · obtain ⟨⟨g⟩, rfl⟩ := obj_tensor.1.2 X
    exact ⟨g, rfl, fun h hh => congrArg (fun Y : HandlebodyCat => Y.genus) (obj_tensor.1.1 hh)⟩
  · exact fun h => plus_separated.2 (h.trans (signedBoundaryFunctor.map_id _).symm)
  · refine plus_separated.1.trans ?_
    rw [signedBoundaryFunctor.map_id]
    exact forgetSignature.map_id _

/-- The relation holds between the pair of opposite unknots and the identity, and fails between
one unknot and the identity. -/
theorem boundarySignatureRel_values :
    boundarySignatureRel (plus ≫ minus) (𝟙 _) ∧ ¬ boundarySignatureRel plus (𝟙 _) :=
  ⟨boundarySignatureRel_of_map_eq plus_minus, fun h => by
    have h' := h.2
    rw [signature_framed, signature_id_zero] at h'
    simp at h'⟩

/-- The monoidal structure on morphisms is that of 2-handlebodies. -/
theorem signedCobordismMonoidal_whiskerLeft (Z : HandlebodyCat) {X Y : HandlebodyCat}
    (W : X ⟶ Y) :
    signedCobordismMonoidal.whiskerLeft (signedBoundaryFunctor.obj Z)
        (signedBoundaryFunctor.map W) = signedBoundaryFunctor.map (Z ◁ W) :=
  rfl

/-- On the right too, whiskering is that of 2-handlebodies. -/
theorem signedCobordismMonoidal_whiskerRight {X Y : HandlebodyCat} (W : X ⟶ Y)
    (Z : HandlebodyCat) :
    signedCobordismMonoidal.whiskerRight (signedBoundaryFunctor.map W)
        (signedBoundaryFunctor.obj Z) = signedBoundaryFunctor.map (W ▷ Z) :=
  rfl

/-- A sum of two cobordisms with signatures has the sum of the two signatures: whatever
2-handlebody presents it. -/
theorem signedCobordismMonoidal_signature {X Y X' Y' : HandlebodyCat} (W : X ⟶ Y) (W' : X' ⟶ Y')
    (V : X ⊗ X' ⟶ Y ⊗ Y')
    (h : signedBoundaryFunctor.map W ⊗ₘ signedBoundaryFunctor.map W' =
      signedBoundaryFunctor.map V) :
    signature V = signature W + signature W' := by
  rw [← signature_tensorHom W W']
  refine ((map_eq_iff V (W ⊗ₘ W')).1 (h.symm.trans ?_)).2
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Functor.map_comp]
  rfl

/-- The functor takes sums of 2-handlebodies to sums. -/
theorem map_tensorHom {X Y X' Y' : HandlebodyCat} (W : X ⟶ Y) (W' : X' ⟶ Y') :
    signedBoundaryFunctor.map (W ⊗ₘ W') =
      signedBoundaryFunctor.map W ⊗ₘ signedBoundaryFunctor.map W' := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Functor.map_comp]
  rfl

/-- The sum of two cobordisms with signatures is presented by the 2-handlebodies that are front
boundary equivalent to the sum and have the sum of the signatures. -/
theorem signedCobordismMonoidal_pair {X Y X' Y' : HandlebodyCat} (W : X ⟶ Y) (W' : X' ⟶ Y')
    (V : X ⊗ X' ⟶ Y ⊗ Y') :
    signedBoundaryFunctor.map V = signedBoundaryFunctor.map W ⊗ₘ signedBoundaryFunctor.map W' ↔
      boundaryRel V (W ⊗ₘ W') ∧ signature V = signature W + signature W' := by
  rw [← signature_tensorHom W W', ← map_tensorHom, map_eq_iff]

/-- The front boundary of the sum is the sum of the front boundaries. -/
theorem forget_tensorHom {X Y X' Y' : HandlebodyCat} (W : X ⟶ Y) (W' : X' ⟶ Y') :
    forgetSignature.map (signedBoundaryFunctor.map W ⊗ₘ signedBoundaryFunctor.map W') =
      boundaryFunctor.map W ⊗ₘ boundaryFunctor.map W' := by
  rw [← map_tensorHom]
  exact BoundaryFunctorTests.map_tensorHom W W'

/-- The sum is strictly associative, and genus zero is a strict unit: the associators and the
unitors are the identities of equal genera. -/
theorem signedCobordismMonoidal_strict (X Y Z : HandlebodyCat) :
    (∃ h, α_ (signedBoundaryFunctor.obj X) (signedBoundaryFunctor.obj Y)
      (signedBoundaryFunctor.obj Z) = eqToIso h) ∧
      (∃ h, λ_ (signedBoundaryFunctor.obj X) = eqToIso h) ∧
        ∃ h, ρ_ (signedBoundaryFunctor.obj X) = eqToIso h := by
  refine ⟨⟨congrArg (fun g => signedBoundaryFunctor.obj ⟨g⟩) (Nat.add_assoc _ _ _), ?_⟩,
    ⟨congrArg (fun g => signedBoundaryFunctor.obj ⟨g⟩) (Nat.zero_add _), ?_⟩,
    ⟨congrArg (fun g => signedBoundaryFunctor.obj ⟨g⟩) (Nat.add_zero _), ?_⟩⟩
  · exact eqToIso_map signedBoundaryFunctor _
  · exact eqToIso_map signedBoundaryFunctor _
  · exact eqToIso_map signedBoundaryFunctor _

/-- The order of the summands matters: a ribbon morphism to the right of an identity is not the
one to the left. -/
theorem signedCobordismMonoidal_ordered :
    signedCobordismMonoidal.whiskerLeft (signedBoundaryFunctor.obj one)
        (signedBoundaryFunctor.map ribbonHandle) ≠
      signedBoundaryFunctor.map (ribbonHandle ▷ one) := fun h =>
  not_boundaryRel_whiskerLeft_whiskerRight ((map_eq_iff _ _).1 h).1

/-- The braiding is not trivial: its boundary is the braiding of cobordisms. -/
theorem signedCobordismBraided_map (X Y : HandlebodyCat) :
    (signedCobordismBraided.braiding (signedBoundaryFunctor.obj X)
        (signedBoundaryFunctor.obj Y)).hom = signedBoundaryFunctor.map (β_ X Y).hom ∧
      forgetSignature.map (signedBoundaryFunctor.map (β_ X Y).hom) =
        (β_ (boundaryFunctor.obj X) (boundaryFunctor.obj Y)).hom :=
  ⟨rfl, tangleCobordism_map_braiding X Y⟩

/-- The comparison maps of the functor from 2-handlebodies are identities. -/
theorem signedBoundaryFunctor_monoidal_comparison (X Y : HandlebodyCat) :
    signedBoundaryFunctor_monoidal.toLaxMonoidal.μ X Y = 𝟙 _ ∧
      signedBoundaryFunctor_monoidal.toLaxMonoidal.ε = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- The comparison maps of both functors are identities. -/
theorem signedBoundaryFunctor_braided_comparison :
    ((∀ X Y : HandlebodyCat,
        signedBoundaryFunctor_braided.1.toMonoidal.toLaxMonoidal.μ X Y = 𝟙 _) ∧
      signedBoundaryFunctor_braided.1.toMonoidal.toLaxMonoidal.ε = 𝟙 _) ∧
    (∀ X Y : SignedCobordismCat,
        signedBoundaryFunctor_braided.2.toMonoidal.toLaxMonoidal.μ X Y = 𝟙 _) ∧
      signedBoundaryFunctor_braided.2.toMonoidal.toLaxMonoidal.ε = 𝟙 _ :=
  ⟨⟨fun _ _ => rfl, rfl⟩, fun _ _ => rfl, rfl⟩

/-- Both functors carry braidings to braidings. -/
theorem signedBoundaryFunctor_braided_map (X Y : HandlebodyCat) (X' Y' : SignedCobordismCat) :
    Functor.LaxMonoidal.μ signedBoundaryFunctor X Y ≫ signedBoundaryFunctor.map (β_ X Y).hom =
        (β_ (signedBoundaryFunctor.obj X) (signedBoundaryFunctor.obj Y)).hom ≫
          Functor.LaxMonoidal.μ signedBoundaryFunctor Y X ∧
      Functor.LaxMonoidal.μ forgetSignature X' Y' ≫ forgetSignature.map (β_ X' Y').hom =
        (β_ (forgetSignature.obj X') (forgetSignature.obj Y')).hom ≫
          Functor.LaxMonoidal.μ forgetSignature Y' X' :=
  ⟨signedBoundaryFunctor_braided.1.braided X Y, signedBoundaryFunctor_braided.2.braided X' Y'⟩

/-- Two unknots of framing one have signature two. -/
theorem signature_twice_ne : signature (plus ≫ plus) ≠ signature (𝟙 (HandlebodyCat.mk 0)) :=
  fun h' => by
  have h₁ := signature_fill_framedUnknot (.compBelow (framedUnknot true) Context.hole) true
  simp only [Context.fill, (TwoDeformation.comp_id (framedUnknot true)).signature_eq] at h₁
  rw [signature_ofTangle (W := plus ≫ plus) (D := (framedUnknot true).comp (framedUnknot true)) (by
    rw [tangle_comp, tangle_closed, homMk_comp]), h₁, signature_id_zero] at h'
  have h₂ : (framedUnknot true).signature = 1 :=
    (signature_ofTangle (tangle_closed _)).symm.trans (signature_framed true)
  rw [h₂] at h'
  simp at h'

/-- Two unknots of framing one are separated from the identity: the signature is read as an
integer, not by its parity. -/
theorem plus_twice_separated :
    signedBoundaryFunctor.map (plus ≫ plus) ≠ signedBoundaryFunctor.map (𝟙 _) := fun h =>
  signature_twice_ne ((map_eq_iff _ _).1 h).2

/-- Two unknots of framing one have the boundary of the identity and not its signature. -/
theorem boundarySignatureRel_twice :
    boundaryFunctor.map (plus ≫ plus) = boundaryFunctor.map (𝟙 _) ∧
      ¬ boundarySignatureRel (plus ≫ plus) (𝟙 _) :=
  ⟨by rw [Functor.map_comp, BoundaryFunctorTests.map_framedUnknot, Category.comp_id,
      boundaryFunctor.map_id],
    fun h => signature_twice_ne h.2⟩

/-- Any number of blow-ups keeps the front boundary of the identity, and two numbers of them,
counted with signs, are related only if they are equal. -/
theorem boundarySignatureRel_blowUps (n m : ℤ) :
    boundaryFunctor.map (ofDiagram (g := 0) (h := 0) (framedUnknots n)) =
        boundaryFunctor.map (𝟙 (HandlebodyCat.mk 0)) ∧
      (boundarySignatureRel (ofDiagram (g := 0) (h := 0) (framedUnknots n))
        (ofDiagram (g := 0) (h := 0) (framedUnknots m)) ↔ n = m) := by
  have hs (k : ℤ) : signature (ofDiagram (g := 0) (h := 0) (framedUnknots k)) = k := by
    have h₀ : (KirbyDiagram.id 0).signature = 0 :=
      (signature_ofTangle (W := 𝟙 (HandlebodyCat.mk 0)) rfl).symm.trans signature_id_zero
    have h : TwoDeformation ((KirbyDiagram.id 0).tensor (framedUnknots k)) (framedUnknots k) :=
      (TwoDeformation.comp_id _).symm.trans
        ((TwoDeformation.zero_tensor _).trans (TwoDeformation.id_comp _))
    rw [signature_ofTangle (tangle_closed _), ← h.signature_eq, signature_tensor_framedUnknots, h₀,
      zero_add]
  have hb (p : Bool) (j : ℕ) : FrontBoundaryEquiv
      ((fun u => KirbyDiagram.tensor u (framedUnknot p))^[j] (KirbyDiagram.id 0))
      (KirbyDiagram.id 0) := by
    induction j with
    | zero => exact .deformation (.refl _)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (FrontBoundaryEquiv.tensor_congr ih (.blowUp p)).trans
        (.deformation (.tensor_zero _))
  refine ⟨boundaryFunctor_map_eq_of_boundaryRel ?_, fun h => ?_, fun h => h ▸ ⟨rfl, rfl⟩⟩
  · rw [boundaryRel, tangle_closed]
    rcases n with j | j
    · exact hb true j
    · exact hb false (j + 1)
  · rw [← hs n, ← hs m]
    exact h.2

/-- A dotted unknot is traded for an undotted one, and a framed unknot for nothing is no sequence
of trades, though it is a front boundary equivalence. -/
theorem tradeEquiv_values (p : Bool) :
    TradeEquiv (ring 0) (meridianCircle 0) ∧
      FrontBoundaryEquiv (framedUnknot p) (KirbyDiagram.id 0) ∧
        ¬ TradeEquiv (framedUnknot p) (KirbyDiagram.id 0) :=
  ⟨.trade 0, .blowUp p, not_tradeEquiv_framedUnknot p⟩

/-- The classes are those generated by 2-deformations and trades, without blow-ups. -/
theorem map_eq_iff_trades {X Y : HandlebodyCat} {W W' : X ⟶ Y}
    {D D' : KirbyDiagram (2 * X.genus) (2 * Y.genus)} (hD : tangle W = homMk D)
    (hD' : tangle W' = homMk D') :
    signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' ↔ TradeEquiv D D' :=
  signedBoundaryFunctor_map_eq_iff_tradeEquiv hD hD'

/-- Kirby calculus with a fixed signature: diagrams are related by 2-deformations and trades alone
exactly when they have equivalent front boundaries and one signature. -/
theorem trades_suffice {a b : ℕ} (f g : KirbyDiagram a b) :
    TradeEquiv f g ↔ FrontBoundaryEquiv f g ∧ f.signature = g.signature :=
  tradeEquiv_iff

/-- Trading a dotted unknot for an undotted circle around the same strands, anywhere in a diagram,
keeps the class. -/
theorem map_trade {X Y : HandlebodyCat} {W W' : X ⟶ Y} {n : ℕ}
    (T : Context n n (2 * X.genus) (2 * Y.genus)) (hW : tangle W = homMk (T.fill (ring n)))
    (hW' : tangle W' = homMk (T.fill (meridianCircle n))) :
    signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' :=
  signedBoundaryFunctor_map_eq_of_trade T hW hW'

/-- A free dotted unknot and a 0-framed unknot are different handlebodies of one class. -/
theorem trade_unknot :
    signedBoundaryFunctor.map (ofDiagram (g := 0) (h := 0) (ring 0)) =
        signedBoundaryFunctor.map (ofDiagram (g := 0) (h := 0) (meridianCircle 0)) ∧
      ofDiagram (g := 0) (h := 0) (ring 0) ≠ ofDiagram (g := 0) (h := 0) (meridianCircle 0) := by
  refine ⟨map_trade (X := ⟨0⟩) (Y := ⟨0⟩) Context.hole (tangle_closed _) (tangle_closed _),
    fun h => ?_⟩
  have e := congrArg tangle h
  rw [tangle_closed, tangle_closed] at e
  have h' := congrFun (congrFun
    (fluxValue_eq_of_twoDeformation (lk := true) (Quotient.exact e)) ![]) ![]
  revert h'
  change fluxEntry true (ring 0) ![] ![] = fluxEntry true (meridianCircle 0) ![] ![] → False
  decide +kernel

/-- No coarser identification is made: a functor on 2-handlebodies that does not see trades
descends to the classes. -/
theorem map_eq_of_trade_invariant {C : Type*} [Category C] (J : HandlebodyCat ⥤ C)
    (htrade : ∀ (n : ℕ) {g h : ℕ} (T : Context n n (2 * g) (2 * h)),
      J.map (ofDiagram (T.fill (ring n))) = J.map (ofDiagram (T.fill (meridianCircle n))))
    {X Y : HandlebodyCat} {W W' : X ⟶ Y}
    (h : signedBoundaryFunctor.map W = signedBoundaryFunctor.map W') : J.map W = J.map W' :=
  functor_map_eq_of_signedBoundary J htrade h

/-- A blow-up inside any diagram changes the signature by exactly its sign. -/
theorem signature_blowUp {A B : ℕ} (T : Context 0 0 A B) (p : Bool) :
    (T.fill (framedUnknot p)).signature =
      (T.fill (KirbyDiagram.id 0)).signature + if p then 1 else -1 :=
  signature_fill_framedUnknot T p

/-- Over one cobordism the classes differ by separate framed unknots, as many as their signatures
differ, and every number occurs. -/
theorem forget_fibre {a b : ℕ} {f g : KirbyDiagram a b} (h : FrontBoundaryEquiv f g) (n : ℤ) :
    TradeEquiv (f.tensor (framedUnknots (g.signature - f.signature))) g ∧
      (f.tensor (framedUnknots n)).signature = f.signature + n :=
  ⟨h.tradeEquiv_tensor_framedUnknots, signature_tensor_framedUnknots f n⟩

/-- Forgetting the signature of the class of a 2-handlebody gives its front boundary. -/
theorem comp_forgetSignature :
    signedBoundaryFunctor ⋙ forgetSignature = boundaryFunctor.toFunctor :=
  rfl

/-- Composed, the quotient functors from 2-handlebodies to cobordisms with signatures, and on to
cobordisms, are the front boundary with its own monoidal structure. -/
theorem signedBoundaryFunctor_braided_comp :
    NatTrans.IsMonoidal (eqToHom comp_forgetSignature) := by
  refine ⟨?_, fun X Y => ?_⟩
  · exact (Category.comp_id _).trans ((Category.id_comp _).trans (forgetSignature.map_id _))
  · exact ((Category.comp_id _).trans ((Category.id_comp _).trans (forgetSignature.map_id _))).trans
      ((Category.comp_id _).trans (id_tensorHom_id _ _)).symm

/-- Beside the identity of genus one a framed unknot is still seen. -/
theorem whisker_separated :
    signedCobordismMonoidal.whiskerLeft (signedBoundaryFunctor.obj one)
        (signedBoundaryFunctor.map plus) ≠
      signedCobordismMonoidal.whiskerLeft (signedBoundaryFunctor.obj one)
        (signedBoundaryFunctor.map (𝟙 (HandlebodyCat.mk 0))) := fun h => by
  have h' := ((map_eq_iff (one ◁ plus) (one ◁ 𝟙 (HandlebodyCat.mk 0))).1 h).2
  let T : Context 0 0 (2 * (1 + 0)) (2 * (1 + 0)) :=
    .compBelow (strands (Nat.mul_add 2 1 0))
      (.compAbove (.tensorLeft (idDiagram 1) .hole) (strands (Nat.mul_add 2 1 0).symm))
  have e : ∀ (W : HandlebodyCat.mk 0 ⟶ HandlebodyCat.mk 0) (D : KirbyDiagram 0 0),
      tangle W = homMk D → HandlebodyCat.signature (one ◁ W) = (T.fill D).signature :=
    fun W D hD => signature_ofTangle (by
      change pairsTensor (idClass 1) (tangle W) = _
      rw [hD, pairsTensor]
      simp only [T, Context.fill, homMk_comp, homMk_strands]
      rfl)
  rw [e _ _ (tangle_closed _), e _ (KirbyDiagram.id 0) rfl,
    signature_fill_framedUnknot T true] at h'
  simp at h'

/-- The braiding of two punctured tori with signatures is not its inverse. -/
theorem braiding_ne_inv :
    (β_ (signedBoundaryFunctor.obj one) (signedBoundaryFunctor.obj one)).hom ≠
      (β_ (signedBoundaryFunctor.obj one) (signedBoundaryFunctor.obj one)).inv := fun h =>
  BoundaryFunctorTests.map_braiding_ne_inv (congrArg forgetSignature.map h)

/-- The braiding is not symmetric. -/
theorem braiding_not_symmetric :
    (β_ (signedBoundaryFunctor.obj one) (signedBoundaryFunctor.obj one)).hom ≫
        (β_ (signedBoundaryFunctor.obj one) (signedBoundaryFunctor.obj one)).hom ≠ 𝟙 _ := fun h =>
  braiding_ne_inv (by rw [← Category.comp_id (β_ (signedBoundaryFunctor.obj one)
    (signedBoundaryFunctor.obj one)).inv, ← h, Iso.inv_hom_id_assoc])

/-- The braiding is not the image of the inverse crossing of two solid tori. -/
theorem braiding_not_under :
    (β_ (signedBoundaryFunctor.obj one) (signedBoundaryFunctor.obj one)).hom ≠
      signedBoundaryFunctor.map (β_ one one).inv := fun h =>
  braiding_ne_inv (h.trans rfl)

/-- The image of the double crossing of two solid tori is not the identity. -/
theorem signedBoundaryFunctor_not_symmetric :
    signedBoundaryFunctor.map ((β_ one one).hom ≫ (β_ one one).hom) ≠
      𝟙 (signedBoundaryFunctor.obj (one ⊗ one)) := fun h =>
  braiding_not_symmetric ((signedBoundaryFunctor.map_comp _ _).symm.trans h)

/-- The crossing of two bundles of handles has signature zero, in every genus. -/
theorem signature_braiding (X Y : HandlebodyCat) :
    HandlebodyCat.signature (β_ X Y).hom = 0 := by
  rw [signature_ofTangle (W := (β_ X Y).hom) (D := (idDiagram (X.genus + Y.genus)).comp
    (((strands (Nat.mul_add 2 X.genus Y.genus)).comp (crossing (2 * X.genus) (2 * Y.genus))).comp
      (strands (Nat.mul_add 2 Y.genus X.genus).symm))) (by
    simp only [homMk_comp, homMk_strands, Category.assoc]
    rfl)]
  refine HandlebodySignatureTests.signature_eq_zero _ ?_ ?_
  · rintro N G ⟨Z, s₁, s₂, rfl, h₁, h₂⟩
    rw [charges_comp_strands, charges_strands_comp] at h₂
    obtain ⟨u, v, -, -, -, e, rfl⟩ := h₂
    have hv : v.sum = 0 := List.sum_eq_zero fun x hx => by
      have := List.mem_append_left u hx
      rw [← e] at this
      simp [columns] at this
      exact this.2
    rw [HandlebodySignatureTests.charges_idDiagram _ _ _ _ _ h₁, hv, map_zero, add_zero]
  · exact fun N => (charges_iff_exists _ _ _ _).2 ⟨0, fun _ => Submodule.zero_mem _,
      congrArg columns (funext fun _ => (map_zero _).symm),
      congrArg columns (funext fun _ => (map_zero _).symm), by ext; simp⟩

/-- Front boundary equivalence with equal signatures. -/
def signedRel : HomRel HandlebodyCat := fun _ _ W W' =>
  boundaryRel W W' ∧ HandlebodyCat.signature W = HandlebodyCat.signature W'

/-- The relation that trades generate is front boundary equivalence with equal signatures, as
relations on all morphisms of 2-handlebodies. -/
theorem tradeRel_eq_signedRel : tradeRel = @signedRel := by
  funext X Y W W'
  exact propext (tradeRel_iff W W')

/-- Front boundary equivalence with equal signatures is kept by boundary connected sum. -/
theorem signedRel_stable : HomRel.IsStableUnderWhisker signedRel :=
  tradeRel_eq_signedRel ▸ tradeRel_isStableUnderWhisker

/-- The braiding of cobordisms with signatures is the crossing with the integer zero: exactly the
2-handlebodies that are front boundary equivalent to it and have signature zero present it, whether
or not they differ from the crossing by blow-ups of opposite signs. -/
theorem signedCobordismBraided_pair (X Y : HandlebodyCat) (W : X ⊗ Y ⟶ Y ⊗ X) :
    signedBoundaryFunctor.map W = (signedCobordismBraided.braiding (signedBoundaryFunctor.obj X)
        (signedBoundaryFunctor.obj Y)).hom ↔
      boundaryRel W (β_ X Y).hom ∧ HandlebodyCat.signature W = 0 := by
  rw [← signature_braiding X Y]
  exact map_eq_iff W (β_ X Y).hom

/-- **The first surface passes in front of the second one**: the front boundary of the braiding is
the class of two identity cobordisms that cross each other, the first one in front. -/
theorem signedCobordismBraided_front (s t : ℕ) :
    FurtherTheory.IsCobordismBraiding s t (forgetSignature.map
      (signedCobordismBraided.braiding (signedBoundaryFunctor.obj ⟨s⟩)
        (signedBoundaryFunctor.obj ⟨t⟩)).hom) :=
  (tangleCobordism_map_braiding ⟨s⟩ ⟨t⟩).symm ▸ BoundaryFunctorTests.isCobordismBraiding s t

/-- An arc over the handle of the first punctured torus can follow it through the braiding with its
ends on the front face, and cannot with its ends on the back face, where the second handle is in the
way. -/
theorem signedCobordismBraided_arc {N : FiniteTypeFoundations.Cobordism 2 2}
    (hN : FiniteTypeFoundations.CobordismClass.mk N = forgetSignature.map
      (signedCobordismBraided.braiding (signedBoundaryFunctor.obj one)
        (signedBoundaryFunctor.obj one)).hom) (ε : ℤˣ) :
    FurtherTheory.CarriesArc N ε (FurtherTheory.handleArc 0 ε) (FurtherTheory.handleArc 1 ε) ↔
      ε = -1 :=
  FurtherTheory.CobordismBraidingSanity.carriesArc_iff (signedCobordismBraided_front 1 1) hN ε

/-- Beside the braiding a pair of unknots of opposite framings is absorbed and a single one is
not. -/
theorem signedCobordismBraided_blowUp_pair :
    let T := signedBoundaryFunctor.obj one
    (signedCobordismBraided.braiding T T).hom ⊗ₘ signedBoundaryFunctor.map (plus ≫ minus) =
        (signedCobordismBraided.braiding T T).hom ⊗ₘ signedBoundaryFunctor.map (𝟙 _) ∧
      (signedCobordismBraided.braiding T T).hom ⊗ₘ signedBoundaryFunctor.map plus ≠
        (signedCobordismBraided.braiding T T).hom ⊗ₘ signedBoundaryFunctor.map (𝟙 _) := by
  intro T
  refine ⟨by rw [plus_minus], fun h => ?_⟩
  have h' : signedBoundaryFunctor.map ((β_ one one).hom ⊗ₘ plus) =
      signedBoundaryFunctor.map ((β_ one one).hom ⊗ₘ 𝟙 (HandlebodyCat.mk 0)) := by
    refine Eq.trans ?_ (h.trans ?_) <;>
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Functor.map_comp] <;> rfl
  have h'' := ((map_eq_iff _ _).1 h').2
  rw [signature_tensorHom, signature_tensorHom, signature_framed, signature_id_zero] at h''
  simp at h''

/-- The quotient of 2-handlebodies by front boundary equivalence with equal signatures carries the
same braiding. -/
theorem signedCobordismBraided_signedRel :
    HEq signedCobordismBraided
      (@CategoryTheory.Quotient.braidedCategory HandlebodyCat _ _ signedRel
        signedRel_stable _) := by
  have h : ∀ (r : HomRel HandlebodyCat) (hr : HomRel.IsStableUnderWhisker r), tradeRel = @r →
      HEq signedCobordismBraided (@CategoryTheory.Quotient.braidedCategory _ _ _ r hr _) := by
    rintro r hr rfl
    rfl
  exact h _ _ tradeRel_eq_signedRel

/-- The braided structure of the quotient functor carries the braiding of 2-handlebodies to that of
cobordisms with signatures, the crossing with the integer zero. -/
theorem signedBoundaryFunctor_braided_pair (X Y : HandlebodyCat) (W : X ⊗ Y ⟶ Y ⊗ X) :
    signedBoundaryFunctor_braided.1.toMonoidal.toLaxMonoidal.μ X Y ≫ signedBoundaryFunctor.map W =
        (β_ (signedBoundaryFunctor.obj X) (signedBoundaryFunctor.obj Y)).hom ≫
          signedBoundaryFunctor_braided.1.toMonoidal.toLaxMonoidal.μ Y X ↔
      boundaryRel W (β_ X Y).hom ∧ HandlebodyCat.signature W = 0 := by
  refine Iff.trans ?_ (signedCobordismBraided_pair X Y W)
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ↔ _
  erw [Category.id_comp, Category.comp_id]
  rfl

/-- The braided functor is the same as the quotient functor by front boundary equivalence with equal
signatures. -/
theorem signedBoundaryFunctor_braided_signedRel :
    HEq signedBoundaryFunctor_braided.1
      (@CategoryTheory.Quotient.functorBraided HandlebodyCat _ _ signedRel
        signedRel_stable _) := by
  have h : ∀ (r : HomRel HandlebodyCat) (hr : HomRel.IsStableUnderWhisker r), tradeRel = @r →
      HEq signedBoundaryFunctor_braided.1
        (@CategoryTheory.Quotient.functorBraided _ _ _ r hr _) := by
    rintro r hr rfl
    rfl
  exact h _ _ tradeRel_eq_signedRel

/-- Forgetting the signature identifies the classes of front boundary equivalent 2-handlebodies. -/
theorem forgetSignature_map_eq {X Y : HandlebodyCat} {W W' : X ⟶ Y} (h : boundaryRel W W') :
    forgetSignature.map (signedBoundaryFunctor.map W) =
      forgetSignature.map (signedBoundaryFunctor.map W') :=
  boundaryFunctor_map_eq_of_boundaryRel h

/-- Forgetting the signature keeps which of two punctured tori carries a curl. -/
theorem forgetSignature_ordered :
    forgetSignature.map (signedBoundaryFunctor.map (ribbonHandle ▷ one)) =
        boundaryFunctor.map ribbonHandle ▷ boundaryFunctor.obj one ∧
      forgetSignature.map (signedBoundaryFunctor.map (one ◁ ribbonHandle)) ≠
        forgetSignature.map (signedBoundaryFunctor.map (ribbonHandle ▷ one)) :=
  ⟨(BoundaryFunctorTests.map_whisker ribbonHandle one).1, fun h =>
    BoundaryFunctorTests.map_whiskerLeft_ne
      (h.trans (BoundaryFunctorTests.map_whisker ribbonHandle one).1)⟩

/-- Forgetting the signature keeps the crossings of handles and the curls of arcs, and erases two
blow-ups of one sign. -/
theorem forgetSignature_values :
    forgetSignature.map (signedBoundaryFunctor.map (β_ one one).hom) ≠
        forgetSignature.map (signedBoundaryFunctor.map (β_ one one).inv) ∧
      forgetSignature.map (signedBoundaryFunctor.map ribbonHandle) ≠
        forgetSignature.map (𝟙 (signedBoundaryFunctor.obj one)) ∧
      forgetSignature.map (signedBoundaryFunctor.map (plus ≫ plus)) =
        forgetSignature.map (signedBoundaryFunctor.map (𝟙 _)) := by
  refine ⟨BoundaryFunctorTests.map_braiding_ne_inv, fun h => ?_, boundarySignatureRel_twice.1⟩
  exact BoundaryFunctorTests.map_ribbon_ne_id (h.trans (forgetSignature.map_id _))

/-- For every scalar, differing by its powers is a congruence. -/
theorem scalarPowerRel_congruence {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (δ : k) : Congruence (scalarPowerRel (C := C) δ) where
  comp_left f _ _ := fun ⟨n, hn, h⟩ => ⟨n, hn, by rw [h, Linear.comp_smul]⟩
  comp_right g := fun ⟨n, hn, h⟩ => ⟨n, hn, by rw [h, Linear.smul_comp]⟩
  equivalence :=
    ⟨fun f => ⟨0, Or.inr rfl, by simp⟩, fun ⟨n, hn, h⟩ => by
      rcases hn with hδ | rfl
      · exact ⟨-n, Or.inl hδ, by
          rw [h, smul_smul, ← zpow_add₀ hδ, neg_add_cancel, zpow_zero, one_smul]⟩
      · exact ⟨0, Or.inr rfl, by simp [h]⟩,
      fun ⟨n, hn, h⟩ ⟨m, hm, h'⟩ => by
      rcases hn with hδ | rfl
      · exact ⟨m + n, Or.inl hδ, by rw [h', h, smul_smul, zpow_add₀ hδ]⟩
      · exact ⟨m, hm, by simp [h', h]⟩⟩

/-- For an invertible scalar the relation is that of the orbits of the group of its powers, as in
the passage to morphisms up to powers of `δ`. -/
theorem scalarPowerRel_iff_zpowers {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (δ : kˣ) {X Y : C} (f g : X ⟶ Y) :
    scalarPowerRel (δ : k) f g ↔ ∃ u ∈ Subgroup.zpowers δ, g = (u : k) • f := by
  constructor
  · rintro ⟨n, -, h⟩
    exact ⟨δ ^ n, ⟨n, rfl⟩, by simp [h]⟩
  · rintro ⟨-, ⟨n, rfl⟩, h⟩
    exact ⟨n, Or.inl δ.ne_zero, by simp [h]⟩

/-- With `δ = 1`, as for a functor without anomaly, and with `δ = 0`, morphisms are related only
to themselves. -/
theorem scalarPowerRel_trivial {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y : C} (f g : X ⟶ Y) :
    (scalarPowerRel (1 : k) f g ↔ f = g) ∧ (scalarPowerRel (0 : k) f g ↔ f = g) := by
  refine ⟨⟨fun ⟨n, _, h⟩ => by simp [h], fun h => ⟨0, Or.inr rfl, by simp [h]⟩⟩,
    ⟨fun ⟨n, hn, h⟩ => ?_, fun h => ⟨0, Or.inr rfl, by simp [h]⟩⟩⟩
  obtain rfl := hn.resolve_left (not_not.2 rfl)
  simp [h]

/-- Powers in both directions are allowed. -/
theorem scalarPowerRel_half :
    scalarPowerRel (2 : ℚ) (𝟙 (ModuleCat.of ℚ ℚ)) ((1 / 2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)) :=
  ⟨-1, Or.inl two_ne_zero, by norm_num⟩

/-- Zero and other multiples are not powers. -/
theorem scalarPowerRel_not :
    ¬ scalarPowerRel (2 : ℚ) (𝟙 (ModuleCat.of ℚ ℚ)) 0 ∧
      ¬ scalarPowerRel (1 : ℚ) (𝟙 (ModuleCat.of ℚ ℚ)) ((3 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)) := by
  constructor
  · rintro ⟨n, -, h⟩
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ℚ)
    simp at this
    exact zpow_ne_zero n two_ne_zero this.symm
  · rintro ⟨n, -, h⟩
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ℚ)
    simp at this

end Kirby.SignedCobordismCategoryTests

end

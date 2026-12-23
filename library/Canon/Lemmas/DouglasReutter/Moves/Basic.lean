/-
Complete families of representatives and the three identities behind the bistellar moves.
-/
import Canon.DouglasReutter.Invariant

/-!
# The identities of the bistellar moves

The invariance proof of Douglas and Reutter reduces to three identities between products of 10j
symbols on the two halves of the boundary of a 5-simplex (Lemmas 4.3.4 to 4.3.6).  They are
stated here for arbitrary simple labels on the common boundary and arbitrary complete families
of representatives inside, so that no skeleton is fixed.

* `DouglasReutter.Moves.ObjectFamily`, `DouglasReutter.Moves.HomFamily`: complete families of
  pairwise inequivalent simple objects and of pairwise non-isomorphic simple 1-morphisms.
* `DouglasReutter.Moves.contraction`: the canonical element of a space of 2-morphisms and the
  opposite one, evaluated in a function of two variables.
* `DouglasReutter.Moves.posValue`, `DouglasReutter.Moves.negValue`: the 10j symbol of ten
  1-morphisms and five 2-morphisms.
* `DouglasReutter.Moves.IdentityThreeThree`, `DouglasReutter.Moves.IdentityTwoFour`,
  `DouglasReutter.Moves.IdentityOneFive`: the three identities.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)]

variable (B) in
/-- A complete family of simple objects, one from each equivalence class. -/
structure ObjectFamily where
  /-- The number of classes. -/
  card : ℕ
  /-- The representatives. -/
  obj : Fin card → B
  isSimple : ∀ i, IsSimple (obj i)
  eq_of_equivalence : ∀ i j, Nonempty (Bicategory.Equivalence (obj i) (obj j)) → i = j
  exists_equivalence : ∀ A : B, IsSimple A → ∃ i, Nonempty (Bicategory.Equivalence A (obj i))

/-- A complete family of simple 1-morphisms between two objects, one from each isomorphism
class. -/
structure HomFamily (A X : B) where
  /-- The number of classes. -/
  card : ℕ
  /-- The representatives. -/
  hom : Fin card → (A ⟶ X)
  simple : ∀ i, Simple (hom i)
  eq_of_iso : ∀ i j, Nonempty (hom i ≅ hom j) → i = j
  exists_iso : ∀ f : A ⟶ X, Simple f → ∃ i, Nonempty (f ≅ hom i)

variable {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

include h in
/-- A basis of a space of 2-morphisms. -/
noncomputable def homBasis {A X : B} (f g : A ⟶ X) :
    Module.Basis (Fin (Module.finrank k (f ⟶ g))) k (f ⟶ g) :=
  have : FiniteDimensional k (f ⟶ g) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  Module.finBasis k _

/-- The family that is dual to the basis under the trace pairing. -/
noncomputable def homDual {A X : B} (f g : A ⟶ X) (i : Fin (Module.finrank k (f ⟶ g))) :
    g ⟶ f :=
  have := h.isPerfPair_tracePairing S g f
  (h.tracePairing S g f).toPerfPair.symm ((homBasis h f g).coord i)

/-- The sum of `Φ` over a basis and its dual family: for bilinear `Φ` it does not depend on the
basis. -/
noncomputable def contraction {A X : B} (f g : A ⟶ X) (Φ : (f ⟶ g) → (g ⟶ f) → k) : k :=
  ∑ i, Φ (homBasis h f g i) (homDual h S f g i)

section Values

variable {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The 10j symbol of a positive 4-simplex. -/
noncomputable def posValue
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) : k :=
  h.endUnitEquiv (S.backTrace (pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
    (M.interchange t₀₁₂ t₂₃₄).hom a₄ a₂ a₀ b₃ b₁))

/-- The 10j symbol of a negative 4-simplex. -/
noncomputable def negValue
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) : k :=
  h.endUnitEquiv (S.backTrace (pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
    (M.interchange t₀₁₂ t₂₃₄).inv a₁ a₃ b₀ b₂ b₄))

end Values

/-- The identity of the move exchanging three 4-simplices for three (Lemma 4.3.4), for arbitrary
complete families on the two interior triangles. -/
def IdentityThreeThree : Prop :=
  ∀ {o01 o02 o03 o04 o05 o12 o13 o14 o15 o23 o24 o25 o34 o35 o45 : B}
    (_ : IsSimple o01) (_ : IsSimple o02) (_ : IsSimple o03) (_ : IsSimple o04) (_ : IsSimple o05)
      (_ : IsSimple o12) (_ : IsSimple o13) (_ : IsSimple o14) (_ : IsSimple o15)
      (_ : IsSimple o23) (_ : IsSimple o24) (_ : IsSimple o25) (_ : IsSimple o34)
      (_ : IsSimple o35) (_ : IsSimple o45)
    (t012 : M.tensorObj o01 o12 ⟶ o02) (_ : Simple t012)
    (t013 : M.tensorObj o01 o13 ⟶ o03) (_ : Simple t013)
    (t014 : M.tensorObj o01 o14 ⟶ o04) (_ : Simple t014)
    (t015 : M.tensorObj o01 o15 ⟶ o05) (_ : Simple t015)
    (t023 : M.tensorObj o02 o23 ⟶ o03) (_ : Simple t023)
    (t025 : M.tensorObj o02 o25 ⟶ o05) (_ : Simple t025)
    (t034 : M.tensorObj o03 o34 ⟶ o04) (_ : Simple t034)
    (t035 : M.tensorObj o03 o35 ⟶ o05) (_ : Simple t035)
    (t045 : M.tensorObj o04 o45 ⟶ o05) (_ : Simple t045)
    (t123 : M.tensorObj o12 o23 ⟶ o13) (_ : Simple t123)
    (t124 : M.tensorObj o12 o24 ⟶ o14) (_ : Simple t124)
    (t125 : M.tensorObj o12 o25 ⟶ o15) (_ : Simple t125)
    (t134 : M.tensorObj o13 o34 ⟶ o14) (_ : Simple t134)
    (t145 : M.tensorObj o14 o45 ⟶ o15) (_ : Simple t145)
    (t234 : M.tensorObj o23 o34 ⟶ o24) (_ : Simple t234)
    (t235 : M.tensorObj o23 o35 ⟶ o25) (_ : Simple t235)
    (t245 : M.tensorObj o24 o45 ⟶ o25) (_ : Simple t245)
    (t345 : M.tensorObj o34 o45 ⟶ o35) (_ : Simple t345)
    (a0123 : assocLeft M t012 t023 ⟶ assocRight M t123 t013)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (a0134 : assocLeft M t013 t034 ⟶ assocRight M t134 t014)
    (a0145 : assocLeft M t014 t045 ⟶ assocRight M t145 t015)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (b0345 : assocRight M t345 t035 ⟶ assocLeft M t034 t045)
    (a1234 : assocLeft M t123 t134 ⟶ assocRight M t234 t124)
    (a1245 : assocLeft M t124 t145 ⟶ assocRight M t245 t125)
    (a2345 : assocLeft M t234 t245 ⟶ assocRight M t345 t235)
    (R135 : HomFamily (M.tensorObj o13 o35) o15)
    (R024 : HomFamily (M.tensorObj o02 o24) o04),
    (
      ∑ j135, h.dim S (R135.hom j135) *
      contraction h S (assocLeft M t013 t035) (assocRight M (R135.hom j135) t015)
        fun a0135 b0135 =>
      contraction h S (assocLeft M t123 (R135.hom j135)) (assocRight M t235 t125)
        fun a1235 b1235 =>
      contraction h S (assocLeft M t134 t145) (assocRight M t345 (R135.hom j135))
        fun a1345 b1345 =>
        posValue h S t123 t234 t345 t124 t134 t235 t245 t125 (R135.hom j135) t145 a1234 a1245
          a2345 b1235 b1345 *
        posValue h S t013 t134 t345 t014 t034 (R135.hom j135) t145 t015 t035 t045 a0134 a0145
          a1345 b0135 b0345 *
        posValue h S t012 t123 t235 t013 t023 t125 (R135.hom j135) t015 t025 t035 a0123 a0135
          a1235 b0125 b0235
    ) =
    (
      ∑ j024, h.dim S (R024.hom j024) *
      contraction h S (assocLeft M t012 (R024.hom j024)) (assocRight M t124 t014)
        fun a0124 b0124 =>
      contraction h S (assocLeft M t023 t034) (assocRight M t234 (R024.hom j024))
        fun a0234 b0234 =>
      contraction h S (assocLeft M (R024.hom j024) t045) (assocRight M t245 t025)
        fun a0245 b0245 =>
        posValue h S t023 t234 t345 (R024.hom j024) t034 t235 t245 t025 t035 t045 a0234 a0245
          a2345 b0235 b0345 *
        posValue h S t012 t124 t245 t014 (R024.hom j024) t125 t145 t015 t025 t045 a0124 a0145
          a1245 b0125 b0245 *
        posValue h S t012 t123 t234 t013 t023 t124 t134 t014 (R024.hom j024) t034 a0123 a0134
          a1234 b0124 b0234
    )

/-- The identity of the move exchanging two 4-simplices for four (Lemma 4.3.5), for arbitrary
complete families on the interior edge and triangles. -/
def IdentityTwoFour : Prop :=
  ∀ {o01 o02 o03 o04 o05 o12 o13 o14 o15 o23 o25 o34 o35 o45 : B}
    (_ : IsSimple o01) (_ : IsSimple o02) (_ : IsSimple o03) (_ : IsSimple o04) (_ : IsSimple o05)
      (_ : IsSimple o12) (_ : IsSimple o13) (_ : IsSimple o14) (_ : IsSimple o15)
      (_ : IsSimple o23) (_ : IsSimple o25) (_ : IsSimple o34) (_ : IsSimple o35)
      (_ : IsSimple o45)
    (t012 : M.tensorObj o01 o12 ⟶ o02) (_ : Simple t012)
    (t013 : M.tensorObj o01 o13 ⟶ o03) (_ : Simple t013)
    (t014 : M.tensorObj o01 o14 ⟶ o04) (_ : Simple t014)
    (t015 : M.tensorObj o01 o15 ⟶ o05) (_ : Simple t015)
    (t023 : M.tensorObj o02 o23 ⟶ o03) (_ : Simple t023)
    (t025 : M.tensorObj o02 o25 ⟶ o05) (_ : Simple t025)
    (t034 : M.tensorObj o03 o34 ⟶ o04) (_ : Simple t034)
    (t035 : M.tensorObj o03 o35 ⟶ o05) (_ : Simple t035)
    (t045 : M.tensorObj o04 o45 ⟶ o05) (_ : Simple t045)
    (t123 : M.tensorObj o12 o23 ⟶ o13) (_ : Simple t123)
    (t125 : M.tensorObj o12 o25 ⟶ o15) (_ : Simple t125)
    (t134 : M.tensorObj o13 o34 ⟶ o14) (_ : Simple t134)
    (t135 : M.tensorObj o13 o35 ⟶ o15) (_ : Simple t135)
    (t145 : M.tensorObj o14 o45 ⟶ o15) (_ : Simple t145)
    (t235 : M.tensorObj o23 o35 ⟶ o25) (_ : Simple t235)
    (t345 : M.tensorObj o34 o45 ⟶ o35) (_ : Simple t345)
    (a0123 : assocLeft M t012 t023 ⟶ assocRight M t123 t013)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (a0134 : assocLeft M t013 t034 ⟶ assocRight M t134 t014)
    (a0145 : assocLeft M t014 t045 ⟶ assocRight M t145 t015)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (b0345 : assocRight M t345 t035 ⟶ assocLeft M t034 t045)
    (a1235 : assocLeft M t123 t135 ⟶ assocRight M t235 t125)
    (a1345 : assocLeft M t134 t145 ⟶ assocRight M t345 t135)
    (E24 : ObjectFamily B)
    (R024 : ∀ i24, HomFamily (M.tensorObj o02 (E24.obj i24)) o04)
    (R124 : ∀ i24, HomFamily (M.tensorObj o12 (E24.obj i24)) o14)
    (R234 : ∀ i24, HomFamily (M.tensorObj o23 o34) (E24.obj i24))
    (R245 : ∀ i24, HomFamily (M.tensorObj (E24.obj i24) o45) o25),
    (
      contraction h S (assocLeft M t013 t035) (assocRight M t135 t015) fun a0135 b0135 =>
        posValue h S t013 t134 t345 t014 t034 t135 t145 t015 t035 t045 a0134 a0145 a1345 b0135
          b0345 *
        posValue h S t012 t123 t235 t013 t023 t125 t135 t015 t025 t035 a0123 a0135 a1235 b0125
          b0235
    ) =
    (
      ∑ i24, (h.simpleDim S ⟨E24.obj i24, E24.isSimple _⟩)⁻¹ *
      ∑ j024, h.dim S ((R024 i24).hom j024) *
      ∑ j124, h.dim S ((R124 i24).hom j124) *
      ∑ j234, h.dim S ((R234 i24).hom j234) *
      ∑ j245, h.dim S ((R245 i24).hom j245) *
      contraction h S (assocLeft M t012 ((R024 i24).hom j024))
        (assocRight M ((R124 i24).hom j124) t014) fun a0124 b0124 =>
      contraction h S (assocLeft M t023 t034)
        (assocRight M ((R234 i24).hom j234) ((R024 i24).hom j024)) fun a0234 b0234 =>
      contraction h S (assocLeft M ((R024 i24).hom j024) t045)
        (assocRight M ((R245 i24).hom j245) t025) fun a0245 b0245 =>
      contraction h S (assocLeft M t123 t134)
        (assocRight M ((R234 i24).hom j234) ((R124 i24).hom j124)) fun a1234 b1234 =>
      contraction h S (assocLeft M ((R124 i24).hom j124) t145)
        (assocRight M ((R245 i24).hom j245) t125) fun a1245 b1245 =>
      contraction h S (assocLeft M ((R234 i24).hom j234) ((R245 i24).hom j245))
        (assocRight M t345 t235) fun a2345 b2345 =>
        negValue h S t123 ((R234 i24).hom j234) t345 ((R124 i24).hom j124) t134 t235
          ((R245 i24).hom j245) t125 t135 t145 a1345 a1235 b2345 b1245 b1234 *
        posValue h S t023 ((R234 i24).hom j234) t345 ((R024 i24).hom j024) t034 t235
          ((R245 i24).hom j245) t025 t035 t045 a0234 a0245 a2345 b0235 b0345 *
        posValue h S t012 ((R124 i24).hom j124) ((R245 i24).hom j245) t014 ((R024 i24).hom j024)
          t125 t145 t015 t025 t045 a0124 a0145 a1245 b0125 b0245 *
        posValue h S t012 t123 ((R234 i24).hom j234) t013 t023 ((R124 i24).hom j124) t134 t014
          ((R024 i24).hom j024) t034 a0123 a0134 a1234 b0124 b0234
    )

/-- The identity of the move exchanging one 4-simplex for five (Lemma 4.3.6), for arbitrary
complete families on the interior edges and triangles, with the weight of the new vertex. -/
def IdentityOneFive : Prop :=
  ∀ {o01 o02 o03 o05 o12 o13 o15 o23 o25 o35 : B}
    (_ : IsSimple o01) (_ : IsSimple o02) (_ : IsSimple o03) (_ : IsSimple o05) (_ : IsSimple o12)
      (_ : IsSimple o13) (_ : IsSimple o15) (_ : IsSimple o23) (_ : IsSimple o25)
      (_ : IsSimple o35)
    (t012 : M.tensorObj o01 o12 ⟶ o02) (_ : Simple t012)
    (t013 : M.tensorObj o01 o13 ⟶ o03) (_ : Simple t013)
    (t015 : M.tensorObj o01 o15 ⟶ o05) (_ : Simple t015)
    (t023 : M.tensorObj o02 o23 ⟶ o03) (_ : Simple t023)
    (t025 : M.tensorObj o02 o25 ⟶ o05) (_ : Simple t025)
    (t035 : M.tensorObj o03 o35 ⟶ o05) (_ : Simple t035)
    (t123 : M.tensorObj o12 o23 ⟶ o13) (_ : Simple t123)
    (t125 : M.tensorObj o12 o25 ⟶ o15) (_ : Simple t125)
    (t135 : M.tensorObj o13 o35 ⟶ o15) (_ : Simple t135)
    (t235 : M.tensorObj o23 o35 ⟶ o25) (_ : Simple t235)
    (a0123 : assocLeft M t012 t023 ⟶ assocRight M t123 t013)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (a0135 : assocLeft M t013 t035 ⟶ assocRight M t135 t015)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (a1235 : assocLeft M t123 t135 ⟶ assocRight M t235 t125)
    (E04 : ObjectFamily B)
    (E14 : ObjectFamily B)
    (E24 : ObjectFamily B)
    (E34 : ObjectFamily B)
    (E45 : ObjectFamily B)
    (R014 : ∀ i04 i14, HomFamily (M.tensorObj o01 (E14.obj i14)) (E04.obj i04))
    (R024 : ∀ i04 i24, HomFamily (M.tensorObj o02 (E24.obj i24)) (E04.obj i04))
    (R034 : ∀ i04 i34, HomFamily (M.tensorObj o03 (E34.obj i34)) (E04.obj i04))
    (R045 : ∀ i04 i45, HomFamily (M.tensorObj (E04.obj i04) (E45.obj i45)) o05)
    (R124 : ∀ i14 i24, HomFamily (M.tensorObj o12 (E24.obj i24)) (E14.obj i14))
    (R134 : ∀ i14 i34, HomFamily (M.tensorObj o13 (E34.obj i34)) (E14.obj i14))
    (R145 : ∀ i14 i45, HomFamily (M.tensorObj (E14.obj i14) (E45.obj i45)) o15)
    (R234 : ∀ i24 i34, HomFamily (M.tensorObj o23 (E34.obj i34)) (E24.obj i24))
    (R245 : ∀ i24 i45, HomFamily (M.tensorObj (E24.obj i24) (E45.obj i45)) o25)
    (R345 : ∀ i34 i45, HomFamily (M.tensorObj (E34.obj i34) (E45.obj i45)) o35),
    (
        posValue h S t012 t123 t235 t013 t023 t125 t135 t015 t025 t035 a0123 a0135 a1235 b0125
          b0235
    ) =
      (Bicategory.dim B k)⁻¹ *
    (
      ∑ i04, (h.simpleDim S ⟨E04.obj i04, E04.isSimple _⟩)⁻¹ *
      ∑ i14, (h.simpleDim S ⟨E14.obj i14, E14.isSimple _⟩)⁻¹ *
      ∑ i24, (h.simpleDim S ⟨E24.obj i24, E24.isSimple _⟩)⁻¹ *
      ∑ i34, (h.simpleDim S ⟨E34.obj i34, E34.isSimple _⟩)⁻¹ *
      ∑ i45, (h.simpleDim S ⟨E45.obj i45, E45.isSimple _⟩)⁻¹ *
      ∑ j014, h.dim S ((R014 i04 i14).hom j014) *
      ∑ j024, h.dim S ((R024 i04 i24).hom j024) *
      ∑ j034, h.dim S ((R034 i04 i34).hom j034) *
      ∑ j045, h.dim S ((R045 i04 i45).hom j045) *
      ∑ j124, h.dim S ((R124 i14 i24).hom j124) *
      ∑ j134, h.dim S ((R134 i14 i34).hom j134) *
      ∑ j145, h.dim S ((R145 i14 i45).hom j145) *
      ∑ j234, h.dim S ((R234 i24 i34).hom j234) *
      ∑ j245, h.dim S ((R245 i24 i45).hom j245) *
      ∑ j345, h.dim S ((R345 i34 i45).hom j345) *
      contraction h S (assocLeft M t012 ((R024 i04 i24).hom j024))
        (assocRight M ((R124 i14 i24).hom j124) ((R014 i04 i14).hom j014)) fun a0124 b0124 =>
      contraction h S (assocLeft M t013 ((R034 i04 i34).hom j034))
        (assocRight M ((R134 i14 i34).hom j134) ((R014 i04 i14).hom j014)) fun a0134 b0134 =>
      contraction h S (assocLeft M ((R014 i04 i14).hom j014) ((R045 i04 i45).hom j045))
        (assocRight M ((R145 i14 i45).hom j145) t015) fun a0145 b0145 =>
      contraction h S (assocLeft M t023 ((R034 i04 i34).hom j034))
        (assocRight M ((R234 i24 i34).hom j234) ((R024 i04 i24).hom j024)) fun a0234 b0234 =>
      contraction h S (assocLeft M ((R024 i04 i24).hom j024) ((R045 i04 i45).hom j045))
        (assocRight M ((R245 i24 i45).hom j245) t025) fun a0245 b0245 =>
      contraction h S (assocLeft M ((R034 i04 i34).hom j034) ((R045 i04 i45).hom j045))
        (assocRight M ((R345 i34 i45).hom j345) t035) fun a0345 b0345 =>
      contraction h S (assocLeft M t123 ((R134 i14 i34).hom j134))
        (assocRight M ((R234 i24 i34).hom j234) ((R124 i14 i24).hom j124)) fun a1234 b1234 =>
      contraction h S (assocLeft M ((R124 i14 i24).hom j124) ((R145 i14 i45).hom j145))
        (assocRight M ((R245 i24 i45).hom j245) t125) fun a1245 b1245 =>
      contraction h S (assocLeft M ((R134 i14 i34).hom j134) ((R145 i14 i45).hom j145))
        (assocRight M ((R345 i34 i45).hom j345) t135) fun a1345 b1345 =>
      contraction h S (assocLeft M ((R234 i24 i34).hom j234) ((R245 i24 i45).hom j245))
        (assocRight M ((R345 i34 i45).hom j345) t235) fun a2345 b2345 =>
        negValue h S t123 ((R234 i24 i34).hom j234) ((R345 i34 i45).hom j345)
          ((R124 i14 i24).hom j124) ((R134 i14 i34).hom j134) t235 ((R245 i24 i45).hom j245) t125
          t135 ((R145 i14 i45).hom j145) a1345 a1235 b2345 b1245 b1234 *
        posValue h S t023 ((R234 i24 i34).hom j234) ((R345 i34 i45).hom j345)
          ((R024 i04 i24).hom j024) ((R034 i04 i34).hom j034) t235 ((R245 i24 i45).hom j245) t025
          t035 ((R045 i04 i45).hom j045) a0234 a0245 a2345 b0235 b0345 *
        negValue h S t013 ((R134 i14 i34).hom j134) ((R345 i34 i45).hom j345)
          ((R014 i04 i14).hom j014) ((R034 i04 i34).hom j034) t135 ((R145 i14 i45).hom j145) t015
          t035 ((R045 i04 i45).hom j045) a0345 a0135 b1345 b0145 b0134 *
        posValue h S t012 ((R124 i14 i24).hom j124) ((R245 i24 i45).hom j245)
          ((R014 i04 i14).hom j014) ((R024 i04 i24).hom j024) t125 ((R145 i14 i45).hom j145) t015
          t025 ((R045 i04 i45).hom j045) a0124 a0145 a1245 b0125 b0245 *
        posValue h S t012 t123 ((R234 i24 i34).hom j234) t013 t023 ((R124 i14 i24).hom j124)
          ((R134 i14 i34).hom j134) ((R014 i04 i14).hom j014) ((R024 i04 i24).hom j024)
          ((R034 i04 i34).hom j034) a0123 a0134 a1234 b0124 b0234
    )

end DouglasReutter.Moves

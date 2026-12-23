/-
Locality and strong additivity of the fusion of two defects.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.Dual.Continuations
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.NormalHom.Basic

/-!
# The fusion of two defects is local and strongly additive

In a fusion of defects the images of the two defects commute: on the standard interval they act
as `a ⊠ 1` and `1 ⊠ b` on a Connes fusion, and every interval embeds into this one or into its
reverse.  As the two images generate, locality and strong additivity of the fusion follow from
those of the two defects on their continued parts.

## Main results

* `FieldTheoryResults.ConformalNets.FusionAxioms.commute_left_right`: the two images commute.
* `FieldTheoryResults.ConformalNets.FusionAxioms.apply_mem`: maps out of a fusion are controlled by the two
  images.
* `FieldTheoryResults.ConformalNets.FusionAxioms.locality_white`, …, `additivity_black`: the seven axioms of
  a defect other than the vacuum sector axiom.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets.FusionAxioms

open ConformalNet ConformalNet.BiInterval ConformalNet.BicolouredNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- An oriented map preserves commutation. -/
theorem map_comm {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) {a b : M.Elements}
    (h : a * b = b * a) : φ a * φ b = φ b * φ a := by
  by_cases hp : p
  · rw [← hφ.map_mul hp, ← hφ.map_mul hp, h]
  · rw [← hφ.map_mul_rev hp, ← hφ.map_mul_rev hp, h]

section Ranges

variable {I J : BiInterval} {K L : Interval}

/-- A white subinterval seen inside the left part. -/
def inLeftPart (g : WhiteEmb K I) : WhiteEmb K I.leftPart :=
  ⟨⟨fun u => ⟨g.toFun u, (g.toFun u).2.1,
    (g.neg u).le.trans (show (0 : ℝ) ≤ 1 / 3 by norm_num)⟩,
    g.toEmb.exists_extension⟩, g.neg⟩

/-- A black subinterval seen inside the right part. -/
def inRightPart (g : BlackEmb K I) : BlackEmb K I.rightPart :=
  ⟨⟨fun u => ⟨g.toFun u,
    (show (-(1 / 3) : ℝ) ≤ 0 by norm_num).trans (g.pos u).le, (g.toFun u).2.2⟩,
    g.toEmb.exists_extension⟩, g.pos⟩

/-- The white subinterval covers the same points inside the left part. -/
theorem range_inLeftPart (g : WhiteEmb K I) :
    (inLeftPart g).toEmb.range = g.toEmb.range := rfl

/-- The black subinterval covers the same points inside the right part. -/
theorem range_inRightPart (g : BlackEmb K I) :
    (inRightPart g).toEmb.range = g.toEmb.range := rfl

/-- The white points covered by a left continuation are covered by the embedding. -/
theorem mem_range_of_left {f : Emb I J} {f' : Emb I.leftPart J.leftPart}
    (h : IsLeftContinuation f f') {t : ℝ} (ht : t ∈ f'.toEmb.range) (h0 : t < 0) :
    t ∈ f.toEmb.range := by
  obtain ⟨x, rfl⟩ := ht
  have hx : (x : ℝ) < 0 := lt_of_not_ge fun hx => by
    have := (h x).1 hx
    exact absurd (this ▸ h0) (not_lt.2 hx)
  exact ⟨⟨x, x.2.1, hx.le.trans I.hi_pos.le⟩, ((h x).2 _ rfl hx.le).symm⟩

/-- The black points covered by a right continuation are covered by the embedding. -/
theorem mem_range_of_right {f : Emb I J} {f' : Emb I.rightPart J.rightPart}
    (h : IsRightContinuation f f') {t : ℝ} (ht : t ∈ f'.toEmb.range) (h0 : 0 < t) :
    t ∈ f.toEmb.range := by
  obtain ⟨x, rfl⟩ := ht
  have hx : 0 < (x : ℝ) := lt_of_not_ge fun hx => by
    have := (h x).1 hx
    exact absurd (this ▸ h0) (not_lt.2 hx)
  exact ⟨⟨x, I.lo_neg.le.trans hx.le, x.2.2⟩, ((h x).2 _ rfl hx.le).symm⟩

/-- A left continuation covers the continuation and what the embedding covers of the left part. -/
theorem leftContinuation_covers {f : Emb I J} {f' : Emb I.leftPart J.leftPart}
    (h : IsLeftContinuation f f') {t : ℝ} (ht : t ∈ J.leftPart.toInterval.carrier)
    (hf : t < 0 → t ∈ f.toEmb.range) : t ∈ f'.toEmb.range := by
  rcases lt_or_ge t 0 with h0 | h0
  · obtain ⟨y, hy⟩ := hf h0
    have hy0 : (y : ℝ) ≤ 0 := le_of_not_gt fun hgt =>
      absurd (f.apply_pos hgt) (not_lt.2 (hy.le.trans h0.le))
    refine ⟨⟨y, y.2.1, hy0.trans (show (0 : ℝ) ≤ 1 / 3 by norm_num)⟩, ?_⟩
    exact ((h _).2 y rfl hy0).trans hy
  · exact ⟨⟨t, I.lo_neg.le.trans h0, ht.2⟩, (h _).1 h0⟩

/-- A right continuation covers the continuation and what the embedding covers of the right
part. -/
theorem rightContinuation_covers {f : Emb I J} {f' : Emb I.rightPart J.rightPart}
    (h : IsRightContinuation f f') {t : ℝ} (ht : t ∈ J.rightPart.toInterval.carrier)
    (hf : 0 < t → t ∈ f.toEmb.range) : t ∈ f'.toEmb.range := by
  rcases lt_or_ge 0 t with h0 | h0
  · obtain ⟨y, hy⟩ := hf h0
    have hy0 : 0 ≤ (y : ℝ) := le_of_not_gt fun hgt =>
      absurd (f.apply_neg hgt) (not_lt.2 (h0.le.trans hy.ge))
    refine ⟨⟨y, (show (-(1 / 3) : ℝ) ≤ 0 by norm_num).trans hy0, y.2.2⟩, ?_⟩
    exact ((h _).2 y rfl hy0).trans hy
  · exact ⟨⟨t, ht.1, h0.trans I.hi_pos.le⟩, (h _).1 h0⟩

/-- A range is inside its interval. -/
theorem range_subset_carrier {M : Interval} (f : Interval.Emb K M) : f.range ⊆ M.carrier := by
  rintro _ ⟨x, rfl⟩
  exact (f x).2

end Ranges

section Axioms

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  {I J K : BiInterval} {L L' : Interval}

/-- If an interval embeds into one where the two images commute, they commute in it. -/
theorem commute_left_right_of_emb (φ : Fusion D E F) (f : Emb I J)
    (h : ∀ x y, φ.left J x * φ.right J y = φ.right J y * φ.left J x)
    (x : (D.alg I.leftPart).Elements) (y : (E.alg I.rightPart).Elements) :
    φ.left I x * φ.right I y = φ.right I y * φ.left I x := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  apply F.map_injective f
  have hxy := h (D.map f₁ x) (E.map f₂ y)
  rw [φ.left_natural f f₁ hf₁, φ.right_natural f f₂ hf₂] at hxy
  by_cases hp : f.IsPreserving
  · rw [(F.map_oriented f).map_mul hp, (F.map_oriented f).map_mul hp]
    exact hxy
  · rw [(F.map_oriented f).map_mul_rev hp, (F.map_oriented f).map_mul_rev hp]
    exact hxy.symm

/-- **The images of the two defects commute.** -/
theorem commute_left_right (φ : Fusion D E F) (I : BiInterval)
    (x : (D.alg I.leftPart).Elements) (y : (E.alg I.rightPart).Elements) :
    φ.left I x * φ.right I y = φ.right I y * φ.left I x := by
  obtain ⟨f⟩ := I.nonempty_emb (J := standard) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))
  exact commute_left_right_of_emb φ f (fun a b => (φ.commute_left_right_standard a b).eq) x y

/-- A von Neumann algebra that holds the images of the two defects under an oriented map out of
a fusion holds its whole image. -/
theorem apply_mem (φ : Fusion D E F) {M : VonNeumannAlgCat.{0}} {p : Prop}
    {θ : (F.alg I).Elements →ₗ[ℂ] M.Elements} (hθ : IsOrientedHom p θ)
    (R : VonNeumannAlgebra M.space) (hl : ∀ x, (θ (φ.left I x)).1 ∈ R)
    (hr : ∀ y, (θ (φ.right I y)).1 ∈ R) (z : (F.alg I).Elements) : (θ z).1 ∈ R := by
  have key : ∀ {J : BiInterval} {θ : (F.alg J).Elements →ₗ[ℂ] M.Elements},
      IsOrientedHom True θ → (∀ x, (θ (φ.left J x)).1 ∈ R) →
      (∀ y, (θ (φ.right J y)).1 ∈ R) → ∀ z, (θ z).1 ∈ R := by
    intro J θ hθ hl hr z
    let f := hθ.toNormalStarAlgHom True.intro
    exact IsNormalMap.apply_mem_of_generators ((φ.generate J).2 (subset_generated _)) f.rep
      f.isNormalMap_rep R (by
        rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
        · exact ⟨φ.left J x, rfl, hl x⟩
        · exact ⟨φ.right J y, rfl, hr y⟩) z
  by_cases hp : p
  · exact key (θ := θ) ⟨hθ.map_one, hθ.map_star, fun _ => hθ.map_mul hp,
      fun h => absurd True.intro h, hθ.normal⟩ hl hr z
  let b : Emb I.reverse I := ⟨Interval.Emb.id I.toInterval, 1, one_pos, fun _ _ => rfl⟩
  have hb : ¬ b.IsPreserving := by
    show ¬ (!I.positive) = I.positive
    cases I.positive <;> simp
  have hψ : IsOrientedHom True (θ ∘ₗ F.map b) :=
    hθ.comp (F.map_oriented b) (iff_of_true True.intro (iff_of_false hp hb))
  have hz : F.map b (F.map I.flip z) = z := (F.map_comp _ _ z).symm.trans (F.map_id I z)
  obtain ⟨b₁, hb₁⟩ := b.exists_isLeftContinuation
  obtain ⟨b₂, hb₂⟩ := b.exists_isRightContinuation
  rw [← hz]
  refine key hψ (fun x => ?_) (fun y => ?_) _
  · show (θ (F.map b (φ.left _ x))).1 ∈ R
    rw [← φ.left_natural b b₁ hb₁]
    exact hl _
  · show (θ (F.map b (φ.right _ y))).1 ∈ R
    rw [← φ.right_natural b b₂ hb₂]
    exact hr _

/-- An element that commutes with what an embedding makes of the two images, together with its
adjoint, commutes with the whole image of the embedding. -/
theorem commute_map (φ : Fusion D E F) (f : Emb I J)
    (S : Set ((F.alg J).space →L[ℂ] (F.alg J).space))
    (hS : ∀ s ∈ S, star s ∈ S)
    (hl : ∀ x, ∀ s ∈ S, s * (F.map f (φ.left I x)).1 = (F.map f (φ.left I x)).1 * s)
    (hr : ∀ y, ∀ s ∈ S, s * (F.map f (φ.right I y)).1 = (F.map f (φ.right I y)).1 * s)
    (z : (F.alg I).Elements) : ∀ s ∈ S, s * (F.map f z).1 = (F.map f z).1 * s :=
  (mem_ofCommutant_of_star_mem hS).1 <| apply_mem φ (F.map_oriented f) (ofCommutant S)
    (fun x => (mem_ofCommutant_of_star_mem hS).2 (hl x))
    (fun y => (mem_ofCommutant_of_star_mem hS).2 (hr y)) z

/-- A white interval acts through the first defect. -/
theorem white_eq (φ : Fusion D E F) (g : WhiteEmb L J) (x : (A.alg L).Elements) :
    F.white g x = φ.left J (D.white (inLeftPart g) x) :=
  (φ.left_white g (inLeftPart g) (fun _ => rfl) x).symm

/-- A black interval acts through the second defect. -/
theorem black_eq (φ : Fusion D E F) (g : BlackEmb L J) (x : (C.alg L).Elements) :
    F.black g x = φ.right J (E.black (inRightPart g) x) :=
  (φ.right_black g (inRightPart g) (fun _ => rfl) x).symm

/-- **Locality of a bicoloured and a white interval in a fusion.** -/
theorem locality_white (φ : Fusion D E F) (hD : D.IsDefect) (f : Emb I J) (g : WhiteEmb L J)
    (hd : Disjoint (interior f.toEmb.range) (interior g.toEmb.range))
    (x : (F.alg I).Elements) (y : (A.alg L).Elements) :
    F.map f x * F.white g y = F.white g y * F.map f x := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  have hd' : Disjoint (interior f₁.toEmb.range) (interior (inLeftPart g).toEmb.range) := by
    rw [range_inLeftPart g, Set.disjoint_left]
    intro t ht htg
    refine Set.disjoint_left.1 hd (mem_interior.2 ⟨interior f₁.toEmb.range ∩ interior g.toEmb.range,
      fun s hs => ?_, isOpen_interior.inter isOpen_interior, ⟨ht, htg⟩⟩) htg
    obtain ⟨u, hu⟩ := interior_subset hs.2
    exact mem_range_of_left hf₁ (interior_subset hs.1) (hu ▸ g.neg u)
  refine Subtype.ext ((commute_map φ f (Set.range fun v => (F.white g v).1) ?_ (fun a => ?_)
    (fun b => ?_) x _ ⟨y, rfl⟩).symm)
  · rintro _ ⟨v, rfl⟩
    exact ⟨star v, congrArg Subtype.val ((F.white_oriented g).map_star v)⟩
  · rintro _ ⟨v, rfl⟩
    refine congrArg Subtype.val (show F.white g v * F.map f (φ.left I a) =
      F.map f (φ.left I a) * F.white g v from ?_)
    rw [white_eq φ g, ← φ.left_natural f f₁ hf₁]
    exact map_comm (IsOrientedHom.of_hom (φ.left J))
      (hD.locality_white f₁ (inLeftPart g) hd' a v).symm
  · rintro _ ⟨v, rfl⟩
    refine congrArg Subtype.val (show F.white g v * F.map f (φ.right I b) =
      F.map f (φ.right I b) * F.white g v from ?_)
    rw [white_eq φ g, ← φ.right_natural f f₂ hf₂]
    exact commute_left_right φ J _ _

/-- **Locality of a bicoloured and a black interval in a fusion.** -/
theorem locality_black (φ : Fusion D E F) (hE : E.IsDefect) (f : Emb I J) (g : BlackEmb L J)
    (hd : Disjoint (interior f.toEmb.range) (interior g.toEmb.range))
    (x : (F.alg I).Elements) (y : (C.alg L).Elements) :
    F.map f x * F.black g y = F.black g y * F.map f x := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  have hd' : Disjoint (interior f₂.toEmb.range) (interior (inRightPart g).toEmb.range) := by
    rw [range_inRightPart g, Set.disjoint_left]
    intro t ht htg
    refine Set.disjoint_left.1 hd (mem_interior.2 ⟨interior f₂.toEmb.range ∩ interior g.toEmb.range,
      fun s hs => ?_, isOpen_interior.inter isOpen_interior, ⟨ht, htg⟩⟩) htg
    obtain ⟨u, hu⟩ := interior_subset hs.2
    exact mem_range_of_right hf₂ (interior_subset hs.1) (hu ▸ g.pos u)
  refine Subtype.ext ((commute_map φ f (Set.range fun v => (F.black g v).1) ?_ (fun a => ?_)
    (fun b => ?_) x _ ⟨y, rfl⟩).symm)
  · rintro _ ⟨v, rfl⟩
    exact ⟨star v, congrArg Subtype.val ((F.black_oriented g).map_star v)⟩
  · rintro _ ⟨v, rfl⟩
    refine congrArg Subtype.val (show F.black g v * F.map f (φ.left I a) =
      F.map f (φ.left I a) * F.black g v from ?_)
    rw [black_eq φ g, ← φ.left_natural f f₁ hf₁]
    exact (commute_left_right φ J _ _).symm
  · rintro _ ⟨v, rfl⟩
    refine congrArg Subtype.val (show F.black g v * F.map f (φ.right I b) =
      F.map f (φ.right I b) * F.black g v from ?_)
    rw [black_eq φ g, ← φ.right_natural f f₂ hf₂]
    exact map_comm (IsOrientedHom.of_hom (φ.right J))
      (hE.locality_black f₂ (inRightPart g) hd' b v).symm

/-- **Locality of two white intervals in a fusion.** -/
theorem locality_white_white (φ : Fusion D E F) (hD : D.IsDefect) (f : WhiteEmb L J)
    (g : WhiteEmb L' J) (hd : Disjoint (interior f.toEmb.range) (interior g.toEmb.range))
    (x : (A.alg L).Elements) (y : (A.alg L').Elements) :
    F.white f x * F.white g y = F.white g y * F.white f x := by
  rw [white_eq φ, white_eq φ]
  exact map_comm (IsOrientedHom.of_hom (φ.left J))
    (hD.locality_white_white (inLeftPart f) (inLeftPart g) hd x y)

/-- **Locality of two black intervals in a fusion.** -/
theorem locality_black_black (φ : Fusion D E F) (hE : E.IsDefect) (f : BlackEmb L J)
    (g : BlackEmb L' J) (hd : Disjoint (interior f.toEmb.range) (interior g.toEmb.range))
    (x : (C.alg L).Elements) (y : (C.alg L').Elements) :
    F.black f x * F.black g y = F.black g y * F.black f x := by
  rw [black_eq φ, black_eq φ]
  exact map_comm (IsOrientedHom.of_hom (φ.right J))
    (hE.locality_black_black (inRightPart f) (inRightPart g) hd x y)

/-- **Locality of a white and a black interval in a fusion.** -/
theorem locality_white_black (φ : Fusion D E F) (f : WhiteEmb L J) (g : BlackEmb L' J)
    (x : (A.alg L).Elements) (y : (C.alg L').Elements) :
    F.white f x * F.black g y = F.black g y * F.white f x := by
  rw [white_eq φ, black_eq φ]
  exact commute_left_right φ J _ _

/-- A von Neumann algebra that holds the two images holds the algebra of a fusion. -/
theorem mem_of_images (φ : Fusion D E F) (R : VonNeumannAlgebra (F.alg I).space)
    (hl : ∀ x, (φ.left I x).1 ∈ R) (hr : ∀ y, (φ.right I y).1 ∈ R)
    {z : (F.alg I).space →L[ℂ] (F.alg I).space} (hz : z ∈ (F.alg I).alg) : z ∈ R :=
  apply_mem φ (IsOrientedHom.of_hom (NormalStarAlgHom.id (F.alg I).alg)) R hl hr ⟨z, hz⟩

/-- **Strong additivity for two bicoloured intervals in a fusion.** -/
theorem additivity (φ : Fusion D E F) (hD : D.IsDefect) (hE : E.IsDefect) (f : Emb I K)
    (g : Emb J K) (hcov : f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier) :
    (F.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (F.map f x).1) ∪ Set.range fun y => (F.map g y).1) := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  obtain ⟨g₁, hg₁⟩ := g.exists_isLeftContinuation
  obtain ⟨g₂, hg₂⟩ := g.exists_isRightContinuation
  have hc₁ : f₁.toEmb.range ∪ g₁.toEmb.range = K.leftPart.toInterval.carrier := by
    refine subset_antisymm (union_subset (range_subset_carrier _) (range_subset_carrier _))
      fun t ht => ?_
    rcases lt_or_ge t 0 with h0 | h0
    · rcases hcov.ge (show t ∈ K.toInterval.carrier from ⟨ht.1, h0.le.trans K.hi_pos.le⟩) with
        h | h
      · exact Or.inl (leftContinuation_covers hf₁ ht fun _ => h)
      · exact Or.inr (leftContinuation_covers hg₁ ht fun _ => h)
    · exact Or.inl (leftContinuation_covers hf₁ ht fun h => absurd h (not_lt.2 h0))
  have hc₂ : f₂.toEmb.range ∪ g₂.toEmb.range = K.rightPart.toInterval.carrier := by
    refine subset_antisymm (union_subset (range_subset_carrier _) (range_subset_carrier _))
      fun t ht => ?_
    rcases lt_or_ge 0 t with h0 | h0
    · rcases hcov.ge (show t ∈ K.toInterval.carrier from ⟨K.lo_neg.le.trans h0.le, ht.2⟩) with
        h | h
      · exact Or.inl (rightContinuation_covers hf₂ ht fun _ => h)
      · exact Or.inr (rightContinuation_covers hg₂ ht fun _ => h)
    · exact Or.inl (rightContinuation_covers hf₂ ht fun h => absurd h (not_lt.2 h0))
  refine ⟨Set.union_subset (Set.range_subset_iff.2 fun x => (F.map f x).2)
    (Set.range_subset_iff.2 fun y => (F.map g y).2), fun U hU z hz => ?_⟩
  refine mem_of_images φ U (fun a => ?_) (fun b => ?_) hz
  · refine IsNormalMap.apply_mem_of_generators
      ((hD.additivity f₁ g₁ hc₁).2 (subset_generated _)) (φ.left K).rep (φ.left K).isNormal U ?_ a
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨D.map f₁ v, rfl,
        hU (Or.inl ⟨φ.left I v, congrArg Subtype.val (φ.left_natural f f₁ hf₁ v).symm⟩)⟩
    · exact ⟨D.map g₁ v, rfl,
        hU (Or.inr ⟨φ.left J v, congrArg Subtype.val (φ.left_natural g g₁ hg₁ v).symm⟩)⟩
  · refine IsNormalMap.apply_mem_of_generators
      ((hE.additivity f₂ g₂ hc₂).2 (subset_generated _)) (φ.right K).rep (φ.right K).isNormal U
      ?_ b
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨E.map f₂ v, rfl,
        hU (Or.inl ⟨φ.right I v, congrArg Subtype.val (φ.right_natural f f₂ hf₂ v).symm⟩)⟩
    · exact ⟨E.map g₂ v, rfl,
        hU (Or.inr ⟨φ.right J v, congrArg Subtype.val (φ.right_natural g g₂ hg₂ v).symm⟩)⟩

/-- **Strong additivity for a bicoloured and a white interval in a fusion.** -/
theorem additivity_white (φ : Fusion D E F) (hD : D.IsDefect) (hE : E.IsDefect) (f : Emb I K)
    (g : WhiteEmb L K) (hcov : f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier) :
    (F.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (F.map f x).1) ∪ Set.range fun y => (F.white g y).1) := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  have hc₁ : f₁.toEmb.range ∪ (inLeftPart g).toEmb.range = K.leftPart.toInterval.carrier := by
    refine subset_antisymm (union_subset (range_subset_carrier _) (range_subset_carrier _))
      fun t ht => ?_
    rcases lt_or_ge t 0 with h0 | h0
    · rcases hcov.ge (show t ∈ K.toInterval.carrier from ⟨ht.1, h0.le.trans K.hi_pos.le⟩) with
        h | h
      · exact Or.inl (leftContinuation_covers hf₁ ht fun _ => h)
      · exact Or.inr h
    · exact Or.inl (leftContinuation_covers hf₁ ht fun h => absurd h (not_lt.2 h0))
  have hc₂ : f₂.toEmb.range ∪ f₂.toEmb.range = K.rightPart.toInterval.carrier := by
    rw [union_self]
    refine subset_antisymm (range_subset_carrier _) fun t ht =>
      rightContinuation_covers hf₂ ht fun h0 => ?_
    rcases hcov.ge (show t ∈ K.toInterval.carrier from ⟨K.lo_neg.le.trans h0.le, ht.2⟩) with
      h | ⟨u, hu⟩
    · exact h
    · exact absurd (hu ▸ g.neg u) (not_lt.2 h0.le)
  refine ⟨Set.union_subset (Set.range_subset_iff.2 fun x => (F.map f x).2)
    (Set.range_subset_iff.2 fun y => (F.white g y).2), fun U hU z hz => ?_⟩
  refine mem_of_images φ U (fun a => ?_) (fun b => ?_) hz
  · refine IsNormalMap.apply_mem_of_generators
      ((hD.additivity_white f₁ (inLeftPart g) hc₁).2 (subset_generated _)) (φ.left K).rep
      (φ.left K).isNormal U ?_ a
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨D.map f₁ v, rfl,
        hU (Or.inl ⟨φ.left I v, congrArg Subtype.val (φ.left_natural f f₁ hf₁ v).symm⟩)⟩
    · exact ⟨D.white (inLeftPart g) v, rfl,
        hU (Or.inr ⟨v, congrArg Subtype.val (white_eq φ g v)⟩)⟩
  · refine IsNormalMap.apply_mem_of_generators
      ((hE.additivity f₂ f₂ hc₂).2 (subset_generated _)) (φ.right K).rep (φ.right K).isNormal U
      ?_ b
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩) <;>
      exact ⟨E.map f₂ v, rfl,
        hU (Or.inl ⟨φ.right I v, congrArg Subtype.val (φ.right_natural f f₂ hf₂ v).symm⟩)⟩

/-- **Strong additivity for a bicoloured and a black interval in a fusion.** -/
theorem additivity_black (φ : Fusion D E F) (hD : D.IsDefect) (hE : E.IsDefect) (f : Emb I K)
    (g : BlackEmb L K) (hcov : f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier) :
    (F.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (F.map f x).1) ∪ Set.range fun y => (F.black g y).1) := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  have hc₁ : f₁.toEmb.range ∪ f₁.toEmb.range = K.leftPart.toInterval.carrier := by
    rw [union_self]
    refine subset_antisymm (range_subset_carrier _) fun t ht =>
      leftContinuation_covers hf₁ ht fun h0 => ?_
    rcases hcov.ge (show t ∈ K.toInterval.carrier from ⟨ht.1, h0.le.trans K.hi_pos.le⟩) with
      h | ⟨u, hu⟩
    · exact h
    · exact absurd (hu ▸ g.pos u) (not_lt.2 h0.le)
  have hc₂ : f₂.toEmb.range ∪ (inRightPart g).toEmb.range = K.rightPart.toInterval.carrier := by
    refine subset_antisymm (union_subset (range_subset_carrier _) (range_subset_carrier _))
      fun t ht => ?_
    rcases lt_or_ge 0 t with h0 | h0
    · rcases hcov.ge (show t ∈ K.toInterval.carrier from ⟨K.lo_neg.le.trans h0.le, ht.2⟩) with
        h | h
      · exact Or.inl (rightContinuation_covers hf₂ ht fun _ => h)
      · exact Or.inr h
    · exact Or.inl (rightContinuation_covers hf₂ ht fun h => absurd h (not_lt.2 h0))
  refine ⟨Set.union_subset (Set.range_subset_iff.2 fun x => (F.map f x).2)
    (Set.range_subset_iff.2 fun y => (F.black g y).2), fun U hU z hz => ?_⟩
  refine mem_of_images φ U (fun a => ?_) (fun b => ?_) hz
  · refine IsNormalMap.apply_mem_of_generators
      ((hD.additivity f₁ f₁ hc₁).2 (subset_generated _)) (φ.left K).rep (φ.left K).isNormal U
      ?_ a
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩) <;>
      exact ⟨D.map f₁ v, rfl,
        hU (Or.inl ⟨φ.left I v, congrArg Subtype.val (φ.left_natural f f₁ hf₁ v).symm⟩)⟩
  · refine IsNormalMap.apply_mem_of_generators
      ((hE.additivity_black f₂ (inRightPart g) hc₂).2 (subset_generated _)) (φ.right K).rep
      (φ.right K).isNormal U ?_ b
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨E.map f₂ v, rfl,
        hU (Or.inl ⟨φ.right I v, congrArg Subtype.val (φ.right_natural f f₂ hf₂ v).symm⟩)⟩
    · exact ⟨E.black (inRightPart g) v, rfl,
        hU (Or.inr ⟨v, congrArg Subtype.val (black_eq φ g v)⟩)⟩

/-- The fusion of two defects is a defect as soon as it satisfies the vacuum sector axiom at its
two ends. -/
theorem isDefect_of_vacuumSector (φ : Fusion D E F) (hD : D.IsDefect) (hE : E.IsDefect)
    (hlo : ∀ (I : BiInterval) {m : ℝ} (h : I.lo < m) (h' : m < 0), I.positive →
      A.ExtendsToDouble (F.alg I) (F.white (I.initialWhite h h'))
        (Interval.Emb.incl (J := (I.toInterval.initial h).doubleLo)
          (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
        (I.toInterval.initial h).reflectLo)
    (hhi : ∀ (I : BiInterval) {m : ℝ} (h : 0 < m) (h' : m < I.hi), I.positive →
      C.ExtendsToDouble (F.alg I) (F.black (I.finalBlack h h'))
        (Interval.Emb.incl (J := (I.toInterval.final h').doubleHi) (le_refl m)
          (by simp only [Interval.doubleHi, Interval.final]; linarith))
        (I.toInterval.final h').reflectHi) : F.IsDefect where
  locality_white := locality_white φ hD
  locality_black := locality_black φ hE
  locality_white_white := locality_white_white φ hD
  locality_black_black := locality_black_black φ hE
  locality_white_black := locality_white_black φ
  additivity := additivity φ hD hE
  additivity_white := additivity_white φ hD hE
  additivity_black := additivity_black φ hD hE
  vacuumSectorLo := hlo
  vacuumSectorHi := hhi

end Axioms

end FieldTheoryResults.ConformalNets.FusionAxioms

/-
The tensor product of two conformal nets is conformal.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectTensor
import Canon.Lemmas.ConformalNet.SmoothLimit
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.SpatialTensor.MiddleExchange
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable
import Canon.Lemmas.VonNeumann.SpatialTensor.Slice

/-!
# The tensor product of two conformal nets

A tensor product of two conformal nets on separable spaces is a conformal net. Locality, strong
additivity and inner covariance hold on the two factors, so everywhere; the split property is the
exchange of the middle factors followed by those of the factors; and standard forms are tensored.

## Main results

* `ConformalNet.Net.TensorProduct.isConformal`: the tensor product is conformal.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- The value of four homomorphisms in a row. -/
private theorem comp₄_apply {H₁ H₂ H₃ H₄ H₅ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄] [CompleteSpace H₄] [NormedAddCommGroup H₅]
    [InnerProductSpace ℂ H₅] [CompleteSpace H₅] {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {P : VonNeumannAlgebra H₃} {Q : VonNeumannAlgebra H₄}
    {R : VonNeumannAlgebra H₅} (h : NormalStarAlgHom Q R) (g : NormalStarAlgHom P Q)
    (f : NormalStarAlgHom N P) (e : NormalStarAlgHom M N) {x : M.toStarSubalgebra}
    {y : N.toStarSubalgebra} {z : P.toStarSubalgebra} {w : Q.toStarSubalgebra}
    (he : e x = y) (hf : f y = z) (hg : g z = w) : h.comp (g.comp (f.comp e)) x = h w :=
  hg ▸ hf ▸ he ▸ rfl

namespace Net.TensorProduct

variable {A B T : Net} (τ : TensorProduct A B T) {I J K : Interval}

include τ

/-- An inverse of the identification with the spatial tensor product, and the maps of the net on
the factors read through it. -/
theorem exists_sections : ∃ σ : ∀ I, NormalStarAlgHom (spatialTensor (A.alg I).alg (B.alg I).alg)
      (T.alg I).alg,
    (∀ I z, σ I (τ.iso I z) = z) ∧ (∀ I w, τ.iso I (σ I w) = w) ∧
      (∀ {I J : Interval} (f : Interval.Emb I J) x,
        T.map f (σ I (leftFactor _ x)) = σ J (leftFactor _ (A.map f x))) ∧
      ∀ {I J : Interval} (f : Interval.Emb I J) y,
        T.map f (σ I (rightFactor _ y)) = σ J (rightFactor _ (B.map f y)) := by
  choose σ hσ hσ' using fun I => (τ.iso I).exists_inverse (τ.bijective I)
  have h₁ : ∀ I z, σ I (τ.iso I z) = z := fun I z => congrArg (fun f => f z) (hσ I)
  have h₂ : ∀ I w, τ.iso I (σ I w) = w := fun I w => congrArg (fun f => f w) (hσ' I)
  refine ⟨σ, h₁, h₂, fun {I J} f x => ?_, fun {I J} f y => ?_⟩
  · exact (h₁ J _).symm.trans (congrArg (σ J) (τ.map_left f _ x (h₂ I _)))
  · exact (h₁ J _).symm.trans (congrArg (σ J) (τ.map_right f _ y (h₂ I _)))

/-- Locality of a tensor product. -/
theorem locality (hA : A.IsConformal) (hB : B.IsConformal) (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hd : Disjoint (interior f.range) (interior g.range))
    (x : (T.alg I).Elements) (y : (T.alg J).Elements) :
    T.map f x * T.map g y = T.map g y * T.map f x := by
  obtain ⟨σ, h₁, h₂, hl, hr⟩ := τ.exists_sections
  -- the left and the right factor commute
  have hlr : ∀ a b, σ K (leftFactor _ a) * σ K (rightFactor _ b) =
      σ K (rightFactor _ b) * σ K (leftFactor _ a) := fun a b => by
    rw [← _root_.map_mul (σ K).toStarAlgHom, ← _root_.map_mul (σ K).toStarAlgHom]
    refine congrArg (σ K) (Subtype.ext (HilbertTensor.ext fun ξ η => ?_))
    show leftAmp a.1 (rightAmp b.1 (tensorVector ξ η)) = rightAmp b.1 (leftAmp a.1 (tensorVector ξ η))
    simp
  have hll : ∀ a a', A.map f a * A.map g a' = A.map g a' * A.map f a := hA.locality f g hd
  have hrr : ∀ b b', B.map f b * B.map g b' = B.map g b' * B.map f b := hB.locality f g hd
  -- so elements of the factors commute
  have hgen : ∀ (v : (T.alg I).Elements) (w : (T.alg J).Elements),
      ((∃ a, τ.iso I v = leftFactor _ a) ∨ ∃ b, τ.iso I v = rightFactor _ b) →
      ((∃ a, τ.iso J w = leftFactor _ a) ∨ ∃ b, τ.iso J w = rightFactor _ b) →
      Commute (T.map f v).1 (T.map g w).1 := by
    intro v w hv hw
    refine congrArg Subtype.val (show T.map f v * T.map g w = T.map g w * T.map f v from ?_)
    have hv' : (∃ a, T.map f v = σ K (leftFactor _ (A.map f a))) ∨
        ∃ b, T.map f v = σ K (rightFactor _ (B.map f b)) := hv.imp
      (fun ⟨a, ha⟩ => ⟨a, (congrArg (T.map f) ((h₁ I v).symm.trans (congrArg (σ I) ha))).trans
        (hl f a)⟩)
      fun ⟨b, hb⟩ => ⟨b, (congrArg (T.map f) ((h₁ I v).symm.trans (congrArg (σ I) hb))).trans
        (hr f b)⟩
    have hw' : (∃ a, T.map g w = σ K (leftFactor _ (A.map g a))) ∨
        ∃ b, T.map g w = σ K (rightFactor _ (B.map g b)) := hw.imp
      (fun ⟨a, ha⟩ => ⟨a, (congrArg (T.map g) ((h₁ J w).symm.trans (congrArg (σ J) ha))).trans
        (hl g a)⟩)
      fun ⟨b, hb⟩ => ⟨b, (congrArg (T.map g) ((h₁ J w).symm.trans (congrArg (σ J) hb))).trans
        (hr g b)⟩
    rcases hv' with ⟨a, ha⟩ | ⟨b, hb⟩ <;> rcases hw' with ⟨a', ha'⟩ | ⟨b', hb'⟩
    · rw [ha, ha', ← _root_.map_mul (σ K).toStarAlgHom,
        ← _root_.map_mul (σ K).toStarAlgHom]
      exact congrArg (σ K) (((_root_.map_mul (leftFactorHom _ _).toStarAlgHom _ _).symm.trans
        (congrArg (leftFactorHom _ _) (hll a a'))).trans
          (_root_.map_mul (leftFactorHom _ _).toStarAlgHom _ _))
    · rw [ha, hb']
      exact hlr _ _
    · rw [hb, ha']
      exact (hlr _ _).symm
    · rw [hb, hb', ← _root_.map_mul (σ K).toStarAlgHom,
        ← _root_.map_mul (σ K).toStarAlgHom]
      exact congrArg (σ K) (((_root_.map_mul (rightFactorHom _ _).toStarAlgHom _ _).symm.trans
        (congrArg (rightFactorHom _ _) (hrr b b'))).trans
          (_root_.map_mul (rightFactorHom _ _).toStarAlgHom _ _))
  have hfac : ∀ (z : (T.alg I).Elements) (w : (T.alg J).Elements),
      ((∃ a, τ.iso I z = leftFactor _ a) ∨ ∃ b, τ.iso I z = rightFactor _ b) →
      Commute (T.map f z).1 (T.map g w).1 := by
    intro z w hz
    have hstar : (∃ a, τ.iso I (star z) = leftFactor _ a) ∨
        ∃ b, τ.iso I (star z) = rightFactor _ b := by
      rcases hz with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨star a, (StarHomClass.map_star (τ.iso I).toStarAlgHom z).trans
          ((congrArg star ha).trans
            (StarHomClass.map_star (leftFactorHom _ _).toStarAlgHom a).symm)⟩
      · exact Or.inr ⟨star b, (StarHomClass.map_star (τ.iso I).toStarAlgHom z).trans
          ((congrArg star hb).trans
            (StarHomClass.map_star (rightFactorHom _ _).toStarAlgHom b).symm)⟩
    have hmem : ∀ w', ((∃ a, τ.iso J w' = leftFactor _ a) ∨
        ∃ b, τ.iso J w' = rightFactor _ b) → ∀ s, s = (T.map f z).1 ∨ s = star (T.map f z).1 →
          Commute s (T.map g w').1 := by
      rintro w' hw' s (rfl | rfl)
      · exact hgen z w' hz hw'
      · rw [show star (T.map f z).1 = (T.map f (star z)).1 from
          (congrArg Subtype.val (T.map_star f z)).symm]
        exact hgen (star z) w' hstar hw'
    refine τ.commute (T.isOrientedHom g)
      (S := {s | s = (T.map f z).1 ∨ s = star (T.map f z).1}) (fun s hs => ?_)
      (fun w' a hw => hmem w' (Or.inl ⟨a, hw⟩)) (fun w' b hw => hmem w' (Or.inr ⟨b, hw⟩))
      w _ (Or.inl rfl)
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (star_star _)
  refine Subtype.ext (τ.commute (T.isOrientedHom f)
    (S := Set.range fun w => (T.map g w).1) ?_ ?_ ?_ x _ ⟨y, rfl⟩).symm.eq
  · rintro _ ⟨w, rfl⟩
    exact ⟨star w, congrArg Subtype.val (T.map_star g w)⟩
  · rintro z a hz _ ⟨w, rfl⟩
    exact (hfac z w (Or.inl ⟨a, hz⟩)).symm
  · rintro z b hz _ ⟨w, rfl⟩
    exact (hfac z w (Or.inr ⟨b, hz⟩)).symm

/-- Strong additivity of a tensor product. -/
theorem strongAdditivity (hA : A.IsConformal) (hB : B.IsConformal) (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hcov : f.range ∪ g.range = K.carrier) :
    (T.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (T.map f x).1) ∪ Set.range (fun y => (T.map g y).1)) := by
  refine ⟨Set.union_subset (Set.range_subset_iff.2 fun x => (T.map f x).2)
    (Set.range_subset_iff.2 fun y => (T.map g y).2), fun Q hQ z hz => ?_⟩
  obtain ⟨σ, h₁, h₂, hl, hr⟩ := τ.exists_sections
  have hid : IsOrientedHom True (LinearMap.id : (T.alg K).Elements →ₗ[ℂ] _) :=
    IsOrientedHom.of_hom (NormalStarAlgHom.id (T.alg K).alg)
  refine τ.apply_mem hid Q (fun w a hw => ?_) (fun w b hw => ?_) ⟨z, hz⟩
  · show w.1 ∈ Q
    rw [← h₁ K w, hw]
    refine IsNormalMap.apply_mem_of_generators (hA.le_generated f g hcov)
      ((σ K).comp (leftFactorHom _ _)).rep ((σ K).comp (leftFactorHom _ _)).isNormal Q ?_ a
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨A.map f v, rfl, hQ (Or.inl ⟨_, congrArg Subtype.val (hl f v)⟩)⟩
    · exact ⟨A.map g v, rfl, hQ (Or.inr ⟨_, congrArg Subtype.val (hl g v)⟩)⟩
  · show w.1 ∈ Q
    rw [← h₁ K w, hw]
    refine IsNormalMap.apply_mem_of_generators (hB.le_generated f g hcov)
      ((σ K).comp (rightFactorHom _ _)).rep ((σ K).comp (rightFactorHom _ _)).isNormal Q ?_ b
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨B.map f v, rfl, hQ (Or.inl ⟨_, congrArg Subtype.val (hr f v)⟩)⟩
    · exact ⟨B.map g v, rfl, hQ (Or.inr ⟨_, congrArg Subtype.val (hr g v)⟩)⟩

/-- The split property of a tensor product. -/
theorem split (hA : A.IsConformal) (hB : B.IsConformal) (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hf : f.IsPreserving) (hg : g.IsPreserving)
    (hd : Disjoint f.range g.range) :
    ∃ Φ : NormalStarAlgHom (spatialTensor (T.alg I).alg (T.alg J).alg) (T.alg K).alg,
      (∀ x, Φ (leftFactor _ x) = T.map f x) ∧ ∀ y, Φ (rightFactor _ y) = T.map g y := by
  obtain ⟨σ, h₁, h₂, hl, hr⟩ := τ.exists_sections
  obtain ⟨ΦA, hAl, hAr⟩ := hA.split f g hf hg hd
  obtain ⟨ΦB, hBl, hBr⟩ := hB.split f g hf hg hd
  refine (NormalStarAlgHom.exists_tensor (τ.iso I) (τ.iso J)).elim fun t ht => ?_
  refine (exists_middleExchange (A.alg I).alg (B.alg I).alg (A.alg J).alg (B.alg J).alg).elim
    fun m hm => ?_
  refine (NormalStarAlgHom.exists_tensor ΦA ΦB).elim fun p hp => ?_
  have back₁ : ∀ z a, τ.iso I z = leftFactor _ a → σ I (leftFactor _ a) = z := fun z a hz =>
    (congrArg (σ I) hz).symm.trans (h₁ I z)
  have back₂ : ∀ z b, τ.iso I z = rightFactor _ b → σ I (rightFactor _ b) = z := fun z b hz =>
    (congrArg (σ I) hz).symm.trans (h₁ I z)
  have back₃ : ∀ z a, τ.iso J z = leftFactor _ a → σ J (leftFactor _ a) = z := fun z a hz =>
    (congrArg (σ J) hz).symm.trans (h₁ J z)
  have back₄ : ∀ z b, τ.iso J z = rightFactor _ b → σ J (rightFactor _ b) = z := fun z b hz =>
    (congrArg (σ J) hz).symm.trans (h₁ J z)
  let Φ := (σ K).comp (p.comp (m.comp t))
  have hleft : ∀ x, Φ (leftFactor _ x) = T.map f x := by
    have h := τ.hom_ext (Φ := (IsOrientedHom.toNormalStarAlgHom (T.isOrientedHom f) hf
      ).toLinear)
      (Ψ := (Φ.comp (leftFactorHom (T.alg I).alg (T.alg J).alg)).toLinear)
      (IsOrientedHom.of_hom _) (IsOrientedHom.of_hom _)
      (fun z a hz => ((comp₄_apply (σ K) p m t ((ht.1 z).trans (congrArg (leftFactor _) hz))
        (hm.1 a) ((hp.1 _).trans (congrArg (leftFactor _) (hAl a)))).trans
          ((hl f a).symm.trans (congrArg (T.map f) (back₁ z a hz)))).symm)
      (fun z b hz => ((comp₄_apply (σ K) p m t ((ht.1 z).trans (congrArg (leftFactor _) hz))
        (hm.2.1 b) ((hp.2 _).trans (congrArg (rightFactor _) (hBl b)))).trans
          ((hr f b).symm.trans (congrArg (T.map f) (back₂ z b hz)))).symm)
    exact fun x => (LinearMap.congr_fun h x).symm
  have hright : ∀ y, Φ (rightFactor _ y) = T.map g y := by
    have h := τ.hom_ext (Φ := (IsOrientedHom.toNormalStarAlgHom (T.isOrientedHom g) hg
      ).toLinear)
      (Ψ := (Φ.comp (rightFactorHom (T.alg I).alg (T.alg J).alg)).toLinear)
      (IsOrientedHom.of_hom _) (IsOrientedHom.of_hom _)
      (fun z a hz => ((comp₄_apply (σ K) p m t ((ht.2 z).trans (congrArg (rightFactor _) hz))
        (hm.2.2.1 a) ((hp.1 _).trans (congrArg (leftFactor _) (hAr a)))).trans
          ((hl g a).symm.trans (congrArg (T.map g) (back₃ z a hz)))).symm)
      (fun z b hz => ((comp₄_apply (σ K) p m t ((ht.2 z).trans (congrArg (rightFactor _) hz))
        (hm.2.2.2 b) ((hp.2 _).trans (congrArg (rightFactor _) (hBr b)))).trans
          ((hr g b).symm.trans (congrArg (T.map g) (back₄ z b hz)))).symm)
    exact fun y => (LinearMap.congr_fun h y).symm
  exact ⟨Φ, hleft, hright⟩

/-- Inner covariance of a tensor product. -/
theorem innerCovariance (hA : A.IsConformal) (hB : B.IsConformal) (f : Interval.Emb I I)
    (hf : f.range = I.carrier)
    (hfix : ∃ ε > (0 : ℝ), ∀ x : I.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f x = x) :
    ∃ u ∈ unitary (T.alg I).Elements, ∀ x, T.map f x = u * x * star u := by
  obtain ⟨σ, h₁, h₂, hl, hr⟩ := τ.exists_sections
  obtain ⟨u, hu, hu'⟩ := hA.innerCovariance f hf hfix
  obtain ⟨v, hv, hv'⟩ := hB.innerCovariance f hf hfix
  obtain ⟨ε, hε, hfx⟩ := hfix
  have hp : f.IsPreserving := SmallNets.isPreserving_of_fixed_ends f hε hfx
  let jA := (σ I).comp (leftFactorHom (A.alg I).alg (B.alg I).alg)
  let jB := (σ I).comp (rightFactorHom (A.alg I).alg (B.alg I).alg)
  have hc : ∀ a b, jA a * jB b = jB b * jA a := fun a b => by
    show σ I _ * σ I _ = σ I _ * σ I _
    rw [← _root_.map_mul (σ I).toStarAlgHom, ← _root_.map_mul (σ I).toStarAlgHom]
    refine congrArg (σ I) (Subtype.ext (HilbertTensor.ext fun ξ η => ?_))
    show leftAmp a.1 (rightAmp b.1 (tensorVector ξ η)) = rightAmp b.1 (leftAmp a.1 (tensorVector ξ η))
    simp
  have huA : jA u ∈ unitary (T.alg I).Elements := Unitary.map_mem jA.toStarAlgHom hu
  have hvB : jB v ∈ unitary (T.alg I).Elements := Unitary.map_mem jB.toStarAlgHom hv
  refine ⟨jA u * jB v, mul_mem huA hvB, fun x => ?_⟩
  let F := ((T.isOrientedHom f).toNormalStarAlgHom hp).comp (σ I)
  have key := IsNormalMap.comp_eq_comp_of_generators
    (Q := spatialTensor (A.alg I).alg (B.alg I).alg)
    (G := tensorGenerators (A.alg I).alg (B.alg I).alg) le_rfl (σ I).rep F.rep
    (σ I).isNormal F.isNormal (jA u * jB v).1 (fun s hs => ?_) (τ.iso I x)
  · have key' : (jA u * jB v) * x = T.map f x * (jA u * jB v) := by
      refine Subtype.ext ?_
      show (jA u * jB v).1 * x.1 = (T.map f x).1 * (jA u * jB v).1
      have e : (jA u * jB v).1 ∘L (σ I (τ.iso I x)).1 =
          (T.map f (σ I (τ.iso I x))).1 ∘L (jA u * jB v).1 := key
      rwa [h₁] at e
    rw [key', mul_assoc, (mul_mem huA hvB).2, mul_one]
  · rcases hs with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · have e : ∀ a, (jA u * jB v) * jA a = T.map f (jA a) * (jA u * jB v) := fun a => by
        show _ = T.map f (σ I (leftFactor _ a)) * _
        rw [hl, hu']
        show _ = jA (u * a * star u) * _
        rw [_root_.map_mul jA.toStarAlgHom, _root_.map_mul jA.toStarAlgHom,
          StarHomClass.map_star jA.toStarAlgHom]
        simp only [mul_assoc]
        rw [← mul_assoc (star (jA u)) (jA u), huA.1, one_mul, hc a v]
      have es := e (star ⟨a, ha⟩)
      refine ⟨leftFactor _ ⟨a, ha⟩, rfl, congrArg Subtype.val (e ⟨a, ha⟩), ?_⟩
      rw [show star (leftFactor (B.alg I).alg (⟨a, ha⟩ : (A.alg I).alg.toStarSubalgebra)) =
        leftFactor _ (star ⟨a, ha⟩) from
          (StarHomClass.map_star (leftFactorHom _ _).toStarAlgHom _).symm]
      exact congrArg Subtype.val es
    · have e : ∀ b, (jA u * jB v) * jB b = T.map f (jB b) * (jA u * jB v) := fun b => by
        show _ = T.map f (σ I (rightFactor _ b)) * _
        rw [hr, hv']
        show _ = jB (v * b * star v) * _
        rw [_root_.map_mul jB.toStarAlgHom, _root_.map_mul jB.toStarAlgHom,
          StarHomClass.map_star jB.toStarAlgHom, hc u v]
        simp only [mul_assoc]
        rw [← mul_assoc (star (jB v)) (jB v), hvB.1, one_mul, hc u b]
      have es := e (star ⟨b, hb⟩)
      refine ⟨rightFactor _ ⟨b, hb⟩, rfl, congrArg Subtype.val (e ⟨b, hb⟩), ?_⟩
      rw [show star (rightFactor (A.alg I).alg (⟨b, hb⟩ : (B.alg I).alg.toStarSubalgebra)) =
        rightFactor _ (star ⟨b, hb⟩) from
          (StarHomClass.map_star (rightFactorHom _ _).toStarAlgHom _).symm]
      exact congrArg Subtype.val es

/-- Extensions to a double of the two factors tensor to one of the tensor product. -/
theorem extendsToDouble_tensor (hsA : ∀ I, TopologicalSpace.SeparableSpace (A.alg I).space)
    (hsB : ∀ I, TopologicalSpace.SeparableSpace (B.alg I).space) {D : Interval}
    (j : Interval.Emb K I) (hj : j.IsPreserving) (s ρ : Interval.Emb K D) (hs : s.IsPreserving)
    (hρ : ¬ ρ.IsPreserving) (hA : A.ExtendsToDouble (A.alg I) (A.map j) s ρ)
    (hB : B.ExtendsToDouble (B.alg I) (B.map j) s ρ) :
    T.ExtendsToDouble (T.alg I) (T.map j) s ρ := by
  obtain ⟨SA, ΦA, hΦA, hAl, hAr⟩ := hA
  obtain ⟨SB, ΦB, hΦB, hBl, hBr⟩ := hB
  have := hsA I
  have := hsB I
  refine (SA.exists_tensor SB).elim fun P hP => hP.elim fun U hU => ?_
  obtain ⟨hPl, hPr, hPl', hPr', -⟩ := hU
  refine (exists_rep_spatialTensor ΦA hΦA ΦB hΦB).elim fun Ψ hΨ => ?_
  obtain ⟨hΨn, hΨl, hΨr⟩ := hΨ
  let Φ : (spatialTensor (A.alg D).alg (B.alg D).alg).toStarSubalgebra →⋆ₐ[ℂ]
      (P.space →L[ℂ] P.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp Ψ
  have hval : ∀ z v, U (Φ z v) = Ψ z (U v) := fun z v => U.apply_symm_apply _
  let u : P.space →L[ℂ] HilbertTensor SA.space SB.space :=
    U.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : ‖u‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact (U.norm_map v).le
  have hΦe : (fun z => Φ z) = fun z => u.adjoint ∘L Ψ z ∘L u := funext fun z =>
    ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      show ⟪w, Φ z v⟫_ℂ = ⟪w, u.adjoint (Ψ z (u v))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (U.inner_map_map _ _).symm.trans (congrArg _ (hval z v))
  refine τ.extendsToDouble ⟨T.map_one j, T.map_star j, fun _ => T.map_mul j hj,
      fun h => absurd True.intro h, T.map_normal j⟩ s ρ hs hρ
    (P.pullback (τ.iso I) (τ.bijective I)) Φ (hΦe ▸ hΨn.compress u hu)
    (fun z x hz => ⟨?_, ?_⟩) fun z y hz => ⟨?_, ?_⟩
  all_goals refine ContinuousLinearMap.ext fun (v : P.space) => U.injective ((hval _ v).trans ?_)
  · show _ = U (P.rep (τ.iso I (T.map j z)) v)
    rw [τ.map_left j z x hz]
    exact (congrArg (fun a : HilbertTensor SA.space SB.space →L[ℂ] _ => a (U v))
      ((hΨl _).trans (congrArg leftAmp (hAl x)))).trans (hPl _ v).symm
  · show _ = U ((P.right (τ.iso I (T.map j z))).unop v)
    rw [τ.map_left j z x hz]
    exact (congrArg (fun a : HilbertTensor SA.space SB.space →L[ℂ] _ => a (U v))
      ((hΨl _).trans (congrArg leftAmp (hAr x)))).trans (hPl' _ v).symm
  · show _ = U (P.rep (τ.iso I (T.map j z)) v)
    rw [τ.map_right j z y hz]
    exact (congrArg (fun a : HilbertTensor SA.space SB.space →L[ℂ] _ => a (U v))
      ((hΨr _).trans (congrArg rightAmp (hBl y)))).trans (hPr _ v).symm
  · show _ = U ((P.right (τ.iso I (T.map j z))).unop v)
    rw [τ.map_right j z y hz]
    exact (congrArg (fun a : HilbertTensor SA.space SB.space →L[ℂ] _ => a (U v))
      ((hΨr _).trans (congrArg rightAmp (hBr y)))).trans (hPr' _ v).symm

/-- Continuity of a tensor product along embeddings that preserve the orientation. -/
theorem continuous_preserving {f : ℕ → Interval.Emb I J} {g : Interval.Emb I J}
    (hf : ∀ᶠ n in atTop, (f n).IsPreserving) (hg : g.IsPreserving)
    (hA : ∀ a b : (A.alg J).space, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : (A.alg I).Elements,
      ‖x.1‖ ≤ 1 → ‖⟪a, (A.map (f n) x).1 b⟫_ℂ - ⟪a, (A.map g x).1 b⟫_ℂ‖ ≤ ε)
    (hB : ∀ a b : (B.alg J).space, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : (B.alg I).Elements,
      ‖x.1‖ ≤ 1 → ‖⟪a, (B.map (f n) x).1 b⟫_ℂ - ⟪a, (B.map g x).1 b⟫_ℂ‖ ≤ ε)
    (ξ η : (T.alg J).space) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : (T.alg I).Elements, ‖x.1‖ ≤ 1 →
      ‖⟪ξ, (T.map (f n) x).1 η⟫_ℂ - ⟪ξ, (T.map g x).1 η⟫_ℂ‖ ≤ ε := by
  classical
  obtain ⟨σ, h₁, h₂, hl, hr⟩ := τ.exists_sections
  let e : ℕ → Interval.Emb I J := fun n => if (f n).IsPreserving then f n else g
  have he : ∀ n, (e n).IsPreserving := fun n => by
    by_cases h : (f n).IsPreserving
    · simp [e, h]
    · simp [e, h, hg]
  have hef : ∀ᶠ n in atTop, e n = f n := hf.mono fun n h => if_pos h
  choose Θ hΘ using fun n => NormalStarAlgHom.exists_tensor
    ((A.isOrientedHom (e n)).toNormalStarAlgHom (he n))
    ((B.isOrientedHom (e n)).toNormalStarAlgHom (he n))
  obtain ⟨Θ₀, hΘ₀⟩ := NormalStarAlgHom.exists_tensor
    ((A.isOrientedHom g).toNormalStarAlgHom hg) ((B.isOrientedHom g).toNormalStarAlgHom hg)
  have key : ∀ (k : Interval.Emb I J) (hk : k.IsPreserving)
      (Φ : NormalStarAlgHom (spatialTensor (A.alg I).alg (B.alg I).alg)
        (spatialTensor (A.alg J).alg (B.alg J).alg)),
      (∀ a, Φ (leftFactor _ a) = leftFactor _ (A.map k a)) →
      (∀ b, Φ (rightFactor _ b) = rightFactor _ (B.map k b)) →
      ∀ z, T.map k z = σ J (Φ (τ.iso I z)) := by
    intro k hk Φ hΦl hΦr z
    refine LinearMap.congr_fun (τ.hom_ext
      (Φ := ((T.isOrientedHom k).toNormalStarAlgHom hk).toLinear)
      (Ψ := ((σ J).comp (Φ.comp (τ.iso I))).toLinear)
      (IsOrientedHom.of_hom _) (IsOrientedHom.of_hom _) (fun z a hz => ?_) fun z b hz => ?_) z
    · show T.map k z = σ J (Φ (τ.iso I z))
      rw [hz, hΦl, ← hl, ← hz, h₁]
    · show T.map k z = σ J (Φ (τ.iso I z))
      rw [hz, hΦr, ← hr, ← hz, h₁]
  have hu := tendsto_tensor_uniform (l := atTop) _ _ _ _ Θ Θ₀ hΘ hΘ₀
    (fun a b δ hδ => (hA a b δ hδ).and hef |>.mono fun n hn x hx => by
      show ‖⟪a, (A.map (e n) x).1 b⟫_ℂ - ⟪a, (A.map g x).1 b⟫_ℂ‖ ≤ δ
      rw [hn.2]; exact hn.1 x hx)
    (fun a b δ hδ => (hB a b δ hδ).and hef |>.mono fun n hn x hx => by
      show ‖⟪a, (B.map (e n) x).1 b⟫_ℂ - ⟪a, (B.map g x).1 b⟫_ℂ‖ ≤ δ
      rw [hn.2]; exact hn.1 x hx)
  let d : ℕ × {z : (spatialTensor (A.alg I).alg (B.alg I).alg).toStarSubalgebra // ‖z.1‖ ≤ 1} →
      (spatialTensor (A.alg J).alg (B.alg J).alg).toStarSubalgebra :=
    fun p => Θ p.1 p.2.1 - Θ₀ p.2.1
  have hd : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ ⊤, ‖(d p).1‖ ≤ 2 := .of_forall fun p =>
    (norm_sub_le _ _).trans ((add_le_add (((Θ p.1).isNormalMap_rep.1 p.2.1).trans p.2.2)
      ((Θ₀.isNormalMap_rep.1 p.2.1).trans p.2.2)).trans_eq one_add_one_eq_two)
  have hlim : Tendsto (fun p => toWOT (d p)) ((atTop : Filter ℕ) ×ˢ ⊤) (𝓝 (toWOT (0 : (spatialTensor (A.alg J).alg (B.alg J).alg).toStarSubalgebra))) := by
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro a b
    have h0 : Tendsto (fun p : ℕ ×
        {z : (spatialTensor (A.alg I).alg (B.alg I).alg).toStarSubalgebra // ‖z.1‖ ≤ 1} =>
        ⟪b, (d p).1 a⟫_ℂ) ((atTop : Filter ℕ) ×ˢ ⊤) (𝓝 0) := (hu b a).congr fun p => by
      show _ = ⟪b, ((Θ p.1 p.2.1).1 - (Θ₀ p.2.1).1) a⟫_ℂ
      rw [sub_apply, inner_sub_right]
    show Tendsto _ _ (𝓝 ⟪b, (0 : HilbertTensor (A.alg J).space (B.alg J).space →L[ℂ]
      HilbertTensor (A.alg J).space (B.alg J).space) a⟫_ℂ)
    rw [zero_apply, inner_zero_right]
    exact h0
  have hT := IsNormalMap.tendsto (σ J).rep (σ J).isNormal hd hlim η ξ
  rw [Metric.tendsto_nhds] at hT
  filter_upwards [(hT ε hε).curry, hef] with n hn hne x hx
  have h := (eventually_top.1 hn) ⟨τ.iso I x, ((τ.iso I).isNormalMap_rep.1 x).trans hx⟩
  rw [key (f n) (hne ▸ he n) (Θ n) (fun a => ((hΘ n).1 a).trans (by rw [← hne]; rfl))
    (fun b => ((hΘ n).2 b).trans (by rw [← hne]; rfl)), key g hg Θ₀ hΘ₀.1 hΘ₀.2]
  rw [map_zero, zero_apply, inner_zero_right, dist_zero_right] at h
  have hsub : (σ J).rep (Θ n (τ.iso I x) - Θ₀ (τ.iso I x)) =
      (σ J (Θ n (τ.iso I x))).1 - (σ J (Θ₀ (τ.iso I x))).1 := map_sub (σ J).rep _ _
  change ‖⟪ξ, (σ J).rep (Θ n (τ.iso I x) - Θ₀ (τ.iso I x)) η⟫_ℂ‖ < ε at h
  rw [hsub, sub_apply, inner_sub_right] at h
  exact h.le

end Net.TensorProduct

namespace Net.TensorProduct

variable {A B T : Net} {I J : Interval}

/-- Continuity of a tensor product. -/
theorem continuous (τ : TensorProduct A B T) (hA : A.IsConformal) (hB : B.IsConformal)
    (f : ℕ → Interval.Emb I J) (g : Interval.Emb I J) (h : Interval.Emb.TendstoSmooth f g)
    (ξ η : (T.alg J).space) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : (T.alg I).Elements, ‖x.1‖ ≤ 1 →
      ‖⟪ξ, (T.map (f n) x).1 η⟫_ℂ - ⟪ξ, (T.map g x).1 η⟫_ℂ‖ ≤ ε := by
  have hev := h.eventually_isPreserving_iff
  by_cases hg : g.IsPreserving
  · exact τ.continuous_preserving (hev.mono fun n hn => hn.2 hg) hg (hA.continuous f g h)
      (hB.continuous f g h) ξ η ε hε
  -- otherwise compose with a reflection
  let r : Interval.Emb I.reverse I := Interval.Emb.reflect 0
    (by simp [Interval.reverse]) (by simp [Interval.reverse])
  let r' : Interval.Emb I I.reverse := Interval.Emb.reflect 0
    (by simp [Interval.reverse]) (by simp [Interval.reverse])
  have hr : ¬ r.IsPreserving := Interval.Emb.not_isPreserving_reflect _ _ _
  have h' := h.comp_reflect r fun x => zero_sub _
  have hk : ∀ (k : Interval.Emb I J) (x : (T.alg I).Elements),
      T.map k x = T.map (k.comp r) (T.map r' x) := fun k x => by
    rw [T.map_comp, ← T.map_comp r r', show r.comp r' = Interval.Emb.id I from
      Interval.Emb.ext (funext fun t => Subtype.ext (sub_sub_cancel (0 : ℝ) (t : ℝ))), T.map_id]
  filter_upwards [τ.continuous_preserving
    (hev.mono fun n hn => (Interval.Emb.isPreserving_comp (f n) r).2
      (iff_of_false (fun hp => hg (hn.1 hp)) hr))
    ((Interval.Emb.isPreserving_comp g r).2 (iff_of_false hg hr))
    (hA.continuous _ _ h') (hB.continuous _ _ h') ξ η ε hε] with n hn x hx
  rw [hk, hk g]
  exact hn _ (((T.map_normal r').1 x).trans hx)

/-- **A tensor product of conformal nets on separable spaces is conformal.** -/
theorem isConformal (τ : TensorProduct A B T) (hA : A.IsConformal) (hB : B.IsConformal)
    (hsep : ∀ I, TopologicalSpace.SeparableSpace (T.alg I).space) : T.IsConformal where
  separable := hsep
  continuous := τ.continuous hA hB
  locality := τ.locality hA hB
  strongAdditivity := τ.strongAdditivity hA hB
  split := τ.split hA hB
  innerCovariance := τ.innerCovariance hA hB
  vacuumSectorLo I m h h' := τ.extendsToDouble_tensor hA.separable hB.separable _
    (fun _ _ hab => hab) _ _ (fun _ _ hab => hab) (by
      intro hp
      have := hp (Interval.Emb.lo_lt_hi (I.initial h))
      change 2 * I.lo - I.lo < 2 * I.lo - m at this
      linarith)
    (hA.vacuumSectorLo I h h') (hB.vacuumSectorLo I h h')
  vacuumSectorHi I m h h' := τ.extendsToDouble_tensor hA.separable hB.separable _
    (fun _ _ hab => hab) _ _ (fun _ _ hab => hab) (by
      intro hp
      have := hp (Interval.Emb.lo_lt_hi (I.final h))
      change 2 * I.hi - m < 2 * I.hi - I.hi at this
      linarith)
    (hA.vacuumSectorHi I h h') (hB.vacuumSectorHi I h h')

end Net.TensorProduct

end ConformalNet

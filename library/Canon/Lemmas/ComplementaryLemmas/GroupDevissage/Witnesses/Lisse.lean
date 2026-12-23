import Canon.AlgebraicGeometry.EllipticCurve.TateModule.Sanity
import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.PowerMap
import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.UnitPoints
import Canon.NT.Witnesses.AlgebraicGeometry.EtaleCohomology.KTheory
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Tate modules that are local systems

If the multiplication by `ℓ` on a commutative group scheme is finite, étale and surjective, the
`ℓ`-adic Tate module is a local system. This holds for the multiplicative group where `ℓ` is
invertible.

## Main results

* `ComplementaryLemmas.GroupDevissage.isLisseEllAdic_of_mulBy`.
* `ComplementaryLemmas.GroupDevissage.isFiniteEtaleCover_mulBy_gm`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry Scheme NT.Witnesses.AlgebraicGeometry.EtaleCohomology.KTheory
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped Obj

noncomputable section

namespace ComplementaryLemmas.GroupDevissage

/-- A finite étale surjective morphism. -/
structure IsFiniteEtaleCover {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop extends
  IsFinite f, AlgebraicGeometry.Etale f, Surjective f

theorem IsFiniteEtaleCover.of_isPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (h : IsPullback g' f' f g) (hf : IsFiniteEtaleCover f) :
    IsFiniteEtaleCover f' where
  __ := MorphismProperty.of_isPullback (P := @IsFinite) h hf.toIsFinite
  __ := MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) h hf.toEtale
  __ := MorphismProperty.of_isPullback (P := @Surjective) h hf.toSurjective

theorem IsFiniteEtaleCover.comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsFiniteEtaleCover f) (hg : IsFiniteEtaleCover g) : IsFiniteEtaleCover (f ≫ g) :=
  have := hf.toIsFinite
  have := hf.toEtale
  have := hf.toSurjective
  have := hg.toIsFinite
  have := hg.toEtale
  have := hg.toSurjective
  { __ := (inferInstance : IsFinite (f ≫ g))
    __ := (inferInstance : AlgebraicGeometry.Etale (f ≫ g))
    __ := (inferInstance : Surjective (f ≫ g)) }

variable {S T : Scheme.{u}}

/-- A scheme over `S` gives a sheaf on the small étale site. -/
theorem isSheaf_yoneda (G : Over S) :
    Presheaf.IsSheaf S.smallEtaleTopology ((Etale.forget S).op ⋙ yoneda.obj G) :=
  haveI : Scheme.etaleTopology.{u}.Subcanonical := .of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
  (Etale.forget S).op_comp_isSheaf S.smallEtaleTopology (etaleTopology.over S)
    ⟨yoneda.obj G, (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩

variable (P : CommGrp (Over S))

/-- The multiplication by `N` on a commutative group scheme. -/
abbrev mulBy (N : ℕ) : P.X ⟶ P.X := (𝟙 P.X) ^ N

theorem comp_mulBy (N : ℕ) {U : Over S} (x : U ⟶ P.X) : x ≫ mulBy P N = x ^ N := by
  rw [comp_pow, Category.comp_id]

/-- The kernel of the multiplication by `N`. -/
abbrev kernelBy (N : ℕ) : Over S := pullback (mulBy P N) η[P.X]

/-- The kernel represents the torsion points. -/
def torsionIso (N : ℕ) :
    torsionPresheaf P N ⋙ forget AddCommGrpCat.{u} ≅ yoneda.obj (kernelBy P N) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun x => pullback.lift (Additive.toMul x).1 (toUnit _) (by
        rw [comp_mulBy]
        exact (Additive.toMul x).2.trans Hom.one_def)
      invFun := fun y => Additive.ofMul ⟨y ≫ pullback.fst _ _, by
        rw [torsionPoints, MonoidHom.mem_ker, powMonoidHom_apply, ← comp_mulBy, Category.assoc,
          pullback.condition, ← Category.assoc, toUnit_unique (y ≫ _) (toUnit _), Hom.one_def]⟩
      left_inv := fun x => Additive.toMul.injective (Subtype.ext (pullback.lift_fst _ _ _))
      right_inv := fun y => pullback.hom_ext (pullback.lift_fst _ _ _) (toUnit_unique _ _) })
    fun f => by
      ext x
      exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans
        ((congrArg (f.unop ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm))
        (toUnit_unique _ _)

/-- The structure map of the kernel is a base change of the multiplication. -/
theorem isPullback_kernelBy_hom (N : ℕ) : IsPullback (pullback.fst (mulBy P N) η[P.X]).left
    (kernelBy P N).hom (mulBy P N).left η[P.X].left := by
  have h := (IsPullback.of_hasPullback (mulBy P N) η[P.X]).map (Over.forget S)
  have hs : (pullback.snd (mulBy P N) η[P.X]).left = (kernelBy P N).hom :=
    (Category.comp_id _).symm.trans (Over.w (pullback.snd (mulBy P N) η[P.X]))
  exact hs ▸ h

/-- Multiplication by `ℓⁿ` on the Tate module. -/
theorem pow_smul_id_app (ℓ m n : ℕ) (U : S.Etaleᵒᵖ)
    (x : ((ellAdicTateModule P ℓ).obj (op m)).obj U) :
    (Additive.toMul ((((ℓ : ℤ) ^ n) • 𝟙 ((ellAdicTateModule P ℓ).obj (op m))).app U x)).1 =
      (Additive.toMul x).1 ^ ℓ ^ n := by
  rw [← Nat.cast_pow, natCast_zsmul, NatTrans.app_nsmul]
  rfl

variable {P}

/-- If the multiplication by `N` is étale and surjective, every point is a multiple of `N` on an
étale cover. -/
theorem exists_cover {N : ℕ} (hN : IsFiniteEtaleCover (mulBy P N).left) (U : S.Etale)
    (x : (Etale.forget S).obj U ⟶ P.X) :
    ∃ (U' : S.Etale) (f : U' ⟶ U) (y : (Etale.forget S).obj U' ⟶ P.X),
      Sieve.generate (Presieve.singleton f) ∈ S.smallEtaleTopology U ∧
        y ^ N = (Etale.forget S).map f ≫ x := by
  have hp := hN.of_isPullback ((IsPullback.of_hasPullback x (mulBy P N)).map (Over.forget S)).flip
  have hW : AlgebraicGeometry.Etale (pullback x (mulBy P N)).hom := by
    rw [← Over.w (pullback.fst x (mulBy P N))]
    have : AlgebraicGeometry.Etale ((Etale.forget S).obj U).hom := U.prop
    have : AlgebraicGeometry.Etale (pullback.fst x (mulBy P N)).left := hp.toEtale
    infer_instance
  let U' : S.Etale := Etale.mk (pullback x (mulBy P N)).hom
  let f : U' ⟶ U := (Etale.forgetFullyFaithful S).preimage (X := U') (pullback.fst x (mulBy P N))
  have hf : (Etale.forget S).map f = pullback.fst x (mulBy P N) :=
    (Etale.forgetFullyFaithful S).map_preimage (X := U') _
  refine ⟨U', f, pullback.snd x (mulBy P N), ?_, ?_⟩
  · rw [← Presieve.ofArrows_pUnit.{0}]
    refine (ofArrows_mem_smallEtaleTopology_iff _).2 (Set.iUnion_eq_univ_iff.2 fun t => ?_)
    obtain ⟨w, hw⟩ := hp.surj t
    exact ⟨⟨⟩, w, (congrArg (fun g => g.left w) hf).trans hw⟩
  · exact (comp_mulBy P N (pullback.snd x (mulBy P N))).symm.trans
      (pullback.condition.symm.trans (congrArg (· ≫ x) hf.symm))

theorem isFiniteEtaleCover_mulBy_pow {ℓ : ℕ} (h : IsFiniteEtaleCover (mulBy P ℓ).left) (n : ℕ) :
    IsFiniteEtaleCover (mulBy P (ℓ ^ n)).left := by
  induction n with
  | zero =>
    rw [pow_zero, mulBy, pow_one]
    exact { __ := (inferInstance : IsFinite (𝟙 P.X.left))
            __ := (inferInstance : AlgebraicGeometry.Etale (𝟙 P.X.left))
            __ := (inferInstance : Surjective (𝟙 P.X.left)) }
  | succ n ih =>
    have hm : mulBy P (ℓ ^ (n + 1)) = mulBy P (ℓ ^ n) ≫ mulBy P ℓ := by
      rw [comp_mulBy, ← pow_mul, pow_succ]
    rw [hm]
    exact ih.comp h

/-- If the multiplication by `ℓ` is finite, étale and surjective, the Tate module is a local
system. -/
theorem isLisseEllAdic_of_mulBy {ℓ : ℕ} (h : IsFiniteEtaleCover (mulBy P ℓ).left) :
    IsLisseEllAdic S ℓ (ellAdicTateModule P ℓ) := by
  have hp := isFiniteEtaleCover_mulBy_pow h
  let e (n : ℕ) : (ellAdicTateModule P ℓ).obj (op n) ⋙ forget AddCommGrpCat.{u} ≅
      (Etale.forget S).op ⋙ yoneda.obj (kernelBy P (ℓ ^ n)) :=
    Functor.isoWhiskerLeft (Etale.forget S).op (torsionIso P (ℓ ^ n))
  refine ⟨fun n => Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
      ((Presheaf.isSheaf_of_iso_iff (e n)).2 (isSheaf_yoneda _)), fun n => ?_,
    fun n => ?_, fun n m h => ?_, fun n m h U s hs => ?_⟩
  · ext U x
    exact Additive.toMul.injective (Subtype.ext
      ((pow_smul_id_app P ℓ n n U x).trans (Additive.toMul x).2))
  · have hk := (hp n).of_isPullback (isPullback_kernelBy_hom P _)
    exact ⟨kernelBy P (ℓ ^ n), hk.toIsFinite, hk.toEtale, ⟨e n⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨fun {U} s => ?_⟩
    obtain ⟨U', f, y, hf, hy⟩ := exists_cover (hp k) U (Additive.toMul s).1
    refine GrothendieckTopology.superset_covering _ ((Sieve.generate_le_iff _ _).2 ?_) hf
    rintro _ _ ⟨⟩
    refine ⟨Additive.ofMul ⟨y, ?_⟩, Additive.toMul.injective (Subtype.ext
      ((ellAdicTateModule_map P ℓ n k (op U') _).trans hy))⟩
    have hs : (Additive.toMul s).1 ^ ℓ ^ n = 1 := (Additive.toMul s).2
    rw [torsionPoints, MonoidHom.mem_ker, powMonoidHom_apply, pow_add, mul_comm, pow_mul, hy,
      ← comp_pow, hs, comp_one]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨U', f, y, hf, hy⟩ := exists_cover (hp n) U.unop (Additive.toMul s).1
    refine GrothendieckTopology.superset_covering _ ((Sieve.generate_le_iff _ _).2 ?_) hf
    rintro _ _ ⟨⟩
    have hs' : (Additive.toMul s).1 ^ ℓ ^ k = 1 :=
      (ellAdicTateModule_map P ℓ n k U s).symm.trans (congrArg (fun z => (Additive.toMul z).1) hs)
    refine ⟨Additive.ofMul ⟨y, ?_⟩, Additive.toMul.injective (Subtype.ext
      ((pow_smul_id_app P ℓ (n + k) n (op U') _).trans hy))⟩
    rw [torsionPoints, MonoidHom.mem_ker, powMonoidHom_apply, pow_add, pow_mul, hy, ← comp_pow,
      hs', comp_one]

/-- The base change of a morphism is a base change of it. -/
theorem isPullback_pullback_map_left {X Y : Over S} (g : X ⟶ Y) (f : T ⟶ S) :
    IsPullback (pullback.fst X.hom f) ((Over.pullback f).map g).left g.left
      (pullback.fst Y.hom f) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd Y.hom f) (v₂₂ := Y.hom) (h₃₁ := f) ?_
    (pullback.lift_fst _ _ _).symm (.of_hasPullback _ _)
  have hf : ((Over.pullback f).map g).left ≫ pullback.snd Y.hom f = pullback.snd X.hom f :=
    Over.w ((Over.pullback f).map g)
  rw [hf, Over.w]
  exact .of_hasPullback _ _

/-- The multiplication on a base change is a base change of the multiplication. -/
theorem isFiniteEtaleCover_mulBy_pullback {N : ℕ} (h : IsFiniteEtaleCover (mulBy P N).left)
    (f : T ⟶ S) : IsFiniteEtaleCover (mulBy ((Over.pullback f).mapCommGrp.obj P) N).left := by
  have hm : mulBy ((Over.pullback f).mapCommGrp.obj P) N = (Over.pullback f).map (mulBy P N) :=
    ((map_pow (Functor.homMonoidHom (Over.pullback f)) (𝟙 P.X) N).trans
      (congrArg (· ^ N) ((Over.pullback f).map_id P.X))).symm
  rw [hm]
  exact h.of_isPullback (isPullback_pullback_map_left _ f)

/-- The multiplication by an invertible number on the multiplicative group is finite, étale and
surjective. -/
theorem isFiniteEtaleCover_mulBy_gm {k : Type u} [Field k] {N : ℕ} (hN : (N : k) ≠ 0) :
    IsFiniteEtaleCover (mulBy (.mk (multiplicativeGroup k)) N).left := by
  have hN0 : (N : ℤ) ≠ 0 := fun h => hN (by rw [Nat.cast_eq_zero.1 h, Nat.cast_zero])
  rw [mulBy, id_pow_eq]
  exact
    { __ := GroupScheme.isFinite_multiplicativeGroupPow k hN0
      __ := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)
        (φ := CommRingCat.ofHom _)).2 (powBialgHom_etale hN)
      __ := GroupScheme.surjective_multiplicativeGroupPow k hN0 }

end ComplementaryLemmas.GroupDevissage

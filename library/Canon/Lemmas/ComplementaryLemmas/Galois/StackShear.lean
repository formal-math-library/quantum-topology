import Canon.Lemmas.ComplementaryLemmas.Galois.GaloisStack
import Canon.Lemmas.ComplementaryLemmas.Galois.Shear

/-!
# Galois maps of stacks of points have an invertible shear

If the map of the stacks of points of a map of schemes is Galois, and there are only finitely many
automorphisms, then these automorphisms identify a disjoint union of copies of the source with its
fibre product. So the spectrum of a finite field extension is Galois on the stacks of points exactly
when the extension is Galois.

## Main results

* `ComplementaryLemmas.Galois.isIso_galoisShear_of_isGalois`
* `ComplementaryLemmas.Galois.isGalois_specOver_iff`
-/

universe u

noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.Galois

variable {S : Scheme.{u}} {A B : Over S} (p : A ⟶ B)

/-- The point of the fibre product of the stacks that belongs to two maps. -/
def pair {T : Over S} (x y : T ⟶ A) (h : x ≫ p = y ≫ p) :
    Comma ((pointsMap p).app (.mk (op T))).toFunctor ((pointsMap p).app (.mk (op T))).toFunctor :=
  ⟨point x, point y, (pointIso h).hom⟩

variable [TopologicalSpace (AutOver (pointsMap p))]
  (d : TranslationFunction (pointsMap p))

/-- A translation function on two maps. -/
def value {T : Over S} (x y : T ⟶ A) (h : x ≫ p = y ≫ p) : C(T.left, AutOver (pointsMap p)) :=
  ((d.translation (.mk (op T))).obj (pair p x y h)).as

/-- A translation function gives an automorphism on each map and its composite with it. -/
theorem value_aut {T : Over S} (x : T ⟶ A) (φ : Aut (Over.mk p.left))
    (h : x ≫ p = (x ≫ overHom p φ.hom) ≫ p) :
    value p d x (x ≫ overHom p φ.hom) h = .const _ (ofAut p φ) := by
  let T' : LocallyDiscrete (Over S)ᵒᵖ := .mk (op T)
  let x' : (pointsStack A).obj T' := point x
  let P := (Pseudofunctor.StrongTrans.shearComponent (pointsMap p)
    (ofAut p φ : EndOverClass (pointsMap p)).out T').obj x'
  let m : P ⟶ pair p x (x ≫ overHom p φ.hom) h :=
    ⟨𝟙 x', (pointIso (x := P.right) (y := (pair p x (x ≫ overHom p φ.hom) h).right)
      (pointHom_shear p φ x')).hom, point_hom_eq _ _⟩
  exact (Discrete.eq_of_hom ((d.translation T').map m)).symm.trans
    (d.translation_shear (ofAut p φ) T' x')

/-- A translation function commutes with restriction. -/
theorem value_comp {T T' : Over S} (f : T' ⟶ T) (x y : T ⟶ A) (h : x ≫ p = y ≫ p) (t : T'.left) :
    value p d (f ≫ x) (f ≫ y) (by simp [h]) t = value p d x y h (f.left t) := by
  let f' : LocallyDiscrete.mk (op T) ⟶ LocallyDiscrete.mk (op T') := f.op.toLoc
  let P := restrictSelfFibre (pointsMap p) f' (pair p x y h)
  let Q := pair p (f ≫ x) (f ≫ y) (by simp [h])
  let m : P ⟶ Q := ⟨𝟙 Q.left, 𝟙 Q.right, point_hom_eq _ _⟩
  have e := Discrete.eq_of_hom ((d.translation _).map m)
  exact congrArg (fun g : C(T'.left, AutOver (pointsMap p)) => g t) (e.symm.trans
    (d.translation_restrict f' (pair p x y h)))

/-- Where the second map is the composite of the first with an automorphism after restriction along
`f`, the value of a translation function is this automorphism. -/
theorem value_apply {T T' : Over S} (f : T' ⟶ T) {x y : T ⟶ A} (h : x ≫ p = y ≫ p)
    (φ : Aut (Over.mk p.left)) (hφ : f ≫ y = (f ≫ x) ≫ overHom p φ.hom) (t : T'.left) :
    value p d x y h (f.left t) = ofAut p φ := by
  have key : ∀ (z : T' ⟶ A) (_ : z = (f ≫ x) ≫ overHom p φ.hom) (h' : (f ≫ x) ≫ p = z ≫ p),
      value p d (f ≫ x) z h' t = ofAut p φ := by
    rintro _ rfl h'
    rw [value_aut]
    rfl
  rw [← value_comp]
  exact key _ hφ _

variable {p d} in
/-- If a translation function makes the shear an equivalence, the second map is determined by the
first and the value. -/
theorem eq_of_value_eq (hd : ∀ T, ((Comma.fst ((pointsMap p).app T).toFunctor
    ((pointsMap p).app T).toFunctor).prod' (d.translation T)).IsEquivalence) {T : Over S}
    {x y y' : T ⟶ A} {h : x ≫ p = y ≫ p} {h' : x ≫ p = y' ≫ p}
    (e : value p d x y h = value p d x y' h') : y = y' := by
  have := hd (.mk (op T))
  let F := (Comma.fst ((pointsMap p).app (.mk (op T))).toFunctor
    ((pointsMap p).app (.mk (op T))).toFunctor).prod' (d.translation (.mk (op T)))
  let j : F.obj (pair p x y h) ≅ F.obj (pair p x y' h') :=
    Iso.prod (Iso.refl _) (eqToIso (Discrete.ext e))
  exact pointHom_eq (F.preimage j.hom).right

/-- **A finite covering that is Galois on the stacks of points has an invertible shear.** -/
theorem isIso_galoisShear_of_isGalois (p : A ⟶ B) [Finite (Aut (Over.mk p.left))]
    (h : Pseudofunctor.StrongTrans.IsGalois (pointsMap p)) : IsIso (autShear p.left) := by
  change IsIso (Sigma.desc (graphMap p.left))
  obtain ⟨_, _, _, _, _, d, hd⟩ := h.isEquivalence_shear
  have : Finite (AutOver (pointsMap p)) := Finite.of_equiv _ (autOverEquiv p)
  have hw (z : pullback p.left p.left ⟶ A.left) (hz : z ≫ p.left = pullback.fst _ _ ≫ p.left) :
      z ≫ A.hom = pullback.fst p.left p.left ≫ A.hom := by
    rw [← Over.w p, ← Category.assoc, hz, Category.assoc]
  let T : Over S := Over.mk (pullback.fst p.left p.left ≫ A.hom)
  let x : T ⟶ A := Over.homMk (pullback.fst p.left p.left)
  let y : T ⟶ A := Over.homMk (pullback.snd p.left p.left) (hw _ pullback.condition.symm)
  have hxy : x ≫ p = y ≫ p := Over.OverMorphism.ext pullback.condition
  let γ := value p d x y hxy
  have hγ : IsLocallyConstant γ := (IsLocallyConstant.iff_continuous _).2 γ.continuous
  obtain ⟨f, hf, hc⟩ := exists_sheetIndex (pullback.fst p.left p.left)
    (hγ.comp (autOverEquiv p).symm)
  have hc' (t : T.left) : γ t = ofAut p (sheetIndex f t) := by
    rw [hc]
    exact ((autOverEquiv p).apply_symm_apply _).symm
  refine ⟨f, ?_, ?_⟩
  · refine hom_ext_sheetIndex ?_ (funext fun z => ?_)
    · rw [Category.assoc, hf, shear_fst, Category.id_comp]
    · obtain ⟨a, ha⟩ := (sheetIndex_eq_iff (𝟙 _) z (sheetIndex (𝟙 _) z)).1 rfl
      generalize sheetIndex (𝟙 _) z = φ at a ha ⊢
      obtain rfl : _ = z := ha
      have h1 : (Sigma.ι (fun _ : Aut (Over.mk p.left) => A.left) φ ≫
          Sigma.desc (graphMap p.left)) ≫ pullback.fst p.left p.left = 𝟙 A.left := by
        rw [ι_shear, pullback.lift_fst]
      have h2 : (Sigma.ι (fun _ : Aut (Over.mk p.left) => A.left) φ ≫
          Sigma.desc (graphMap p.left)) ≫ pullback.snd p.left p.left = φ.hom.left := by
        rw [ι_shear, pullback.lift_snd]
      let k : A ⟶ T := Over.homMk (Sigma.ι (fun _ : Aut (Over.mk p.left) => A.left) φ ≫
        Sigma.desc (graphMap p.left)) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ A.hom) h1).trans (Category.id_comp _)))
      have hk : k ≫ y = (k ≫ x) ≫ overHom p φ.hom := Over.OverMorphism.ext
        (h2.trans ((congrArg (· ≫ φ.hom.left) h1).trans (Category.id_comp _)).symm)
      exact (ofAut_bijective p).1 ((hc' _).symm.trans (value_apply p d k hxy φ hk a))
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, shear_fst, hf, Category.id_comp]
    · have hy : (f ≫ Sigma.desc (graphMap p.left) ≫ pullback.snd p.left p.left) ≫ p.left =
          pullback.fst _ _ ≫ p.left := by
        rw [Category.assoc, Category.assoc, ← pullback.condition, shear_fst_assoc,
          ← Category.assoc, hf]
      let y' : T ⟶ A :=
        Over.homMk (f ≫ Sigma.desc (graphMap p.left) ≫ pullback.snd p.left p.left) (hw _ hy)
      have hxy' : x ≫ p = y' ≫ p := Over.OverMorphism.ext hy.symm
      have e : value p d x y' hxy' = γ := ContinuousMap.ext fun t => by
        let U := fiber (isLocallyConstant_sheetIndex f) (sheetIndex f t)
        let g : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι
        have hg : g ≫ y' = (g ≫ x) ≫ overHom p (sheetIndex f t).hom := Over.OverMorphism.ext (by
          have h1 := congrArg (· ≫ Sigma.desc (graphMap p.left) ≫ pullback.snd p.left p.left)
            (fiber_comp f (isLocallyConstant_sheetIndex f) rfl (sheetIndex f t))
          simp only [Category.assoc, ι_shear_assoc, pullback.lift_snd] at h1
          have h2 : f ≫ fold _ A.left ≫ (sheetIndex f t).hom.left =
              x.left ≫ (sheetIndex f t).hom.left :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (sheetIndex f t).hom.left) hf)
          refine Eq.trans ?_ ((congrArg (U.ι ≫ ·) h2).trans (Category.assoc _ _ _).symm)
          exact (congrArg (U.ι ≫ ·) (Category.assoc _ _ _).symm).trans h1)
        exact (value_apply p d g hxy' _ hg ⟨t, rfl⟩).trans (hc' t).symm
      have hy' : y' = y := eq_of_value_eq hd e
      rw [Category.assoc, Category.id_comp]
      exact congrArg (fun g : T ⟶ A => g.left) hy'

/-- The spectrum of a field is faithfully flat over that of a subfield. -/
theorem faithfullyFlat_specMap (K L : Type u) [Field K] [Field L] [Algebra K L] :
    FaithfullyFlat (specMap K L) := by
  have h1 : Flat (specMap K L) := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    ((RingHom.flat_algebraMap_iff (R := K) (S := L)).2 inferInstance)
  have h2 : Surjective (specMap K L) := ⟨fun y =>
    ⟨(default : PrimeSpectrum L), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  exact ⟨⟩

/-- The morphism of spectra of a field extension, as a morphism over the spectrum of the ground
field. -/
abbrev specOver (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Over.mk (specMap K L) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
  Over.homMk (specMap K L)

/-- **The spectrum of a finite extension `L/K` is Galois over that of `K` on the stacks of points
exactly when `L/K` is a Galois extension.** -/
theorem isGalois_specOver_iff (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Pseudofunctor.StrongTrans.IsGalois (pointsMap (specOver K L)) ↔ IsGalois K L := by
  rw [← isIso_shear_iff]
  constructor
  · intro h
    have : Finite (Aut (Over.mk (specOver K L).left)) := Finite.of_equiv _ (autEquiv K L).symm
    exact isIso_galoisShear_of_isGalois (specOver K L) h
  · intro h
    have h1 : FaithfullyFlat (specOver K L).left := faithfullyFlat_specMap K L
    have h2 : IsIso (autShear (specOver K L).left) := h
    exact isGalois_pointsMap (specOver K L)

end ComplementaryLemmas.Galois

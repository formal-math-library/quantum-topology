/-
The resolutions of the singular cochains of the open parts.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.CochainBicomplex
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.PushedCochains
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.SectionTruncation

/-!
# The resolutions of the singular cochains of the open parts

The complex of the sections of the singular cochains of the open parts `U_p` of a hypercovering maps
to the total complex of the resolutions of these cochains.  On the parts that belong to one level
and to one term of the canonical resolutions on it, this map is the first row of a double complex.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.toSingular`: the map of these complexes.

## Main results

* `FurtherNotions.CompactifiedHypercovering.toSingular_pushedCoboundary`
* `FurtherNotions.CompactifiedHypercovering.singularSectionsCoboundary_apply`: the coboundary of the
  total complex in terms of the double complexes.
-/

open AlgebraicTopology CategoryTheory Opposite FurtherNotions FurtherNotions.Godement
  FurtherNotions.WeightFiltration TopCat TopologicalSpace ComparisonTheorems.DeligneWeights

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local instance] Module.Grassmannian.classicalTopology

namespace FurtherNotions.CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-- The part of Deligne's complex for the singular cochains that belongs to the level `p` and the
term `a` of the canonical resolutions on it. -/
abbrev Block (p : Fin (r + 1)) (a : ℕ) : Type :=
  ∀ q b, ((power (a + 1)).obj (H.directImage (singularCochains q) p b)).obj (op ⊤)

/-- The differential of this part. -/
def blockD (p : Fin (r + 1)) (a : ℕ) : H.Block p a →ₗ[ℚ] H.Block p a :=
  (cochainBicomplex (H.inclusion p) a).totalD

/-- The part of the complex of the pushed cochains. -/
abbrev Row (p : Fin (r + 1)) (a : ℕ) : Type :=
  ∀ q, ((power (a + 1)).obj (H.pushedCochains p q)).obj (op ⊤)

/-- The differential of this part. -/
def rowD (p : Fin (r + 1)) (a : ℕ) : H.Row p a →ₗ[ℚ] H.Row p a :=
  sequenceD fun q => pushSections (H.inclusion p) a (cochainD _ q)

/-- The sections of the cochains themselves, as elements of the complex of their resolutions. -/
def rowMap (p : Fin (r + 1)) (a : ℕ) : H.Row p a →ₗ[ℚ] H.Block p a :=
  cochainRow (H.inclusion p) a

/-- The sections of the cochains themselves, as elements of the total complex of their
resolutions. -/
def toSingular : Sections H.pushedCochains →ₗ[ℚ] H.SingularSections :=
  LinearMap.pi fun q => LinearMap.pi fun p => LinearMap.pi fun a =>
    LinearMap.proj q ∘ₗ H.rowMap p a ∘ₗ LinearMap.proj a ∘ₗ LinearMap.proj p

/-- The map to the total complex of the resolutions, part by part. -/
theorem toSingular_apply (x : Sections H.pushedCochains) (q : ℕ) (p : Fin (r + 1)) (a b : ℕ) :
    H.toSingular x q p a b = H.rowMap p a (x p a) q b := rfl

/-- The map from the sections of the cochains to those of the first term of their resolution. -/
def rowGerms (p : Fin (r + 1)) (a q : ℕ) :
    ((power (a + 1)).obj (H.pushedCochains p q)).obj (op ⊤) →ₗ[ℚ]
      ((power (a + 1)).obj (H.directImage (singularCochains q) p 0)).obj (op ⊤) :=
  pushSections (H.inclusion p) a (cochainGerms _ q)

/-- The component of degree zero of the resolution consists of the germs of the section. -/
theorem rowMap_zero (p : Fin (r + 1)) (a : ℕ) (x : H.Row p a) (q : ℕ) :
    H.rowMap p a x q 0 = H.rowGerms p a q (x q) :=
  firstRow_zero (B := cochainBicomplex (H.inclusion p) a)
    (fun q => pushSections (H.inclusion p) a (cochainGerms _ q) (x q)) q

/-- The components of positive degree of the resolution vanish. -/
theorem rowMap_succ (p : Fin (r + 1)) (a : ℕ) (x : H.Row p a) (q b : ℕ) :
    H.rowMap p a x q (b + 1) = 0 :=
  firstRow_succ (B := cochainBicomplex (H.inclusion p) a)
    (fun q => pushSections (H.inclusion p) a (cochainGerms _ q) (x q)) q b

/-- The coboundary in terms of the double complexes for the single levels. -/
theorem singularSectionsCoboundary_apply (y : H.SingularSections) (q : ℕ) (p : Fin (r + 1))
    (a b : ℕ) : H.singularSectionsCoboundary y q p a b =
      H.blockD p a (fun q b => y q p a b) q b + (-1 : ℚ) ^ q • ((-1 : ℚ) ^ b •
        outerCoboundary (y q) p a b + (-1 : ℚ) ^ (a + b) •
          levelCoboundary (H.directImageFace (singularCochains q)) (y q) p a b) := by
  have h0 (q b : ℕ) : (cochainBicomplex (H.inclusion p) a).vertical (fun q b => y q p a b) q b =
      (-1 : ℚ) ^ q • innerCoboundary (H.directImageDifferential _) (y q) p a b := by
    rcases b with _ | b
    · exact (smul_zero ((-1 : ℚ) ^ q)).symm
    · rfl
  have h1 (q : ℕ) : H.coefficientCoboundary _ (y q) p a b =
      innerCoboundary (H.directImageDifferential _) (y q) p a b +
        (-1 : ℚ) ^ b • outerCoboundary (y q) p a b + (-1 : ℚ) ^ (a + b) •
          levelCoboundary (H.directImageFace (singularCochains q)) (y q) p a b := rfl
  rcases q with _ | q
  · have h2 : H.blockD p a (fun q b => y q p a b) 0 b =
        innerCoboundary (H.directImageDifferential _) (y 0) p a b :=
      (add_zero _).trans ((h0 0 b).trans (one_smul ℚ _))
    rw [h2, pow_zero, one_smul, ← add_assoc]
    exact h1 0
  · have h2 : H.blockD p a (fun q b => y q p a b) (q + 1) b = (-1 : ℚ) ^ (q + 1) •
        innerCoboundary (H.directImageDifferential _) (y (q + 1)) p a b +
          H.coefficientMap (singularDifferential q) (y q) p a b :=
      congrArg (· + H.coefficientMap (singularDifferential q) (y q) p a b) (h0 (q + 1) b)
    have h3 : H.singularSectionsCoboundary y (q + 1) p a b =
        H.coefficientMap (singularDifferential q) (y q) p a b +
          (-1 : ℚ) ^ (q + 1) • H.coefficientCoboundary _ (y (q + 1)) p a b := rfl
    rw [h2, h3, h1]
    module

/-- The coboundary in terms of the complexes for the single levels. -/
theorem pushedCoboundary_apply (x : Sections H.pushedCochains) (p : Fin (r + 1)) (a q : ℕ) :
    H.pushedCoboundary x p a q = H.rowD p a (x p a) q + ((-1 : ℚ) ^ q • outerCoboundary x p a q +
      (-1 : ℚ) ^ (a + q) • levelCoboundary H.pushedFace x p a q) := by
  have h : H.rowD p a (x p a) q = innerCoboundary H.pushedDifferential x p a q := by
    rcases q with _ | q <;> rfl
  rw [h, ← add_assoc]
  rfl

/-- The map to the resolutions commutes with the differential of the canonical resolutions. -/
theorem outerCoboundary_toSingular (x : Sections H.pushedCochains) (q : ℕ) (p : Fin (r + 1))
    (a : ℕ) : outerCoboundary (H.toSingular x q) p a 0 =
      H.rowGerms p a q (outerCoboundary x p a q) := by
  rcases a with _ | a
  · exact (map_zero (H.rowGerms p 0 q)).symm
  · exact (congrArg (((differential (a + 1)).app (H.directImage (singularCochains q) p 0)).app
      (op ⊤)).hom (H.rowMap_zero p a (x p a) q)).trans
        (congrArg (fun k => (k.app (op ⊤)).hom (x p a q)) ((differential (a + 1)).naturality
          ((Presheaf.pushforward _ (H.inclusion p)).map (cochainGerms _ q))))

/-- The passage to germs commutes with the faces of the hypercovering. -/
theorem germs_directImageFace (q p : ℕ) (hp : p + 1 < r + 1) (j : Fin (p + 2)) :
    (Presheaf.pushforward _ (H.inclusion ⟨p, Nat.lt_of_succ_lt hp⟩)).map (cochainGerms _ q) ≫
        H.directImageFace (singularCochains q) p hp j 0 =
      H.pushedFace p hp j q ≫ (Presheaf.pushforward _ (H.levelFace p hp j)).map
        ((Presheaf.pushforward _ (H.inclusion ⟨p + 1, hp⟩)).map (cochainGerms _ q)) := by
  let f := TopCat.ofHom (H.openPartFace p hp j)
  have h := (differential_along f (onOpensMap (singularCochains q) f) 0).trans
    (congrArg (· ≫ (Presheaf.pushforward _ f).map ((differential 0).app _)) (Category.comp_id _))
  exact ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _).symm.trans
    ((congrArg (Presheaf.pushforward _ (H.inclusion _)).map h).trans
      ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _))

/-- The map to the resolutions commutes with the alternating sum over the faces. -/
theorem levelCoboundary_toSingular (x : Sections H.pushedCochains) (q : ℕ) (p : Fin (r + 1))
    (a : ℕ) : levelCoboundary (H.directImageFace (singularCochains q)) (H.toSingular x q) p a 0 =
      H.rowGerms p a q (levelCoboundary H.pushedFace x p a q) := by
  obtain ⟨p, hp⟩ := p
  rcases p with _ | p
  · exact (map_zero (H.rowGerms ⟨0, hp⟩ a q)).symm
  · rw [levelCoboundary_succ, levelCoboundary_succ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    refine congrArg (HSMul.hSMul _) ?_
    refine (congrArg ((along _ (H.directImageFace (singularCochains q) p hp j 0) (a + 1)).app
      (op ⊤)).hom (H.rowMap_zero _ a (x _ a) q)).trans ?_
    exact congrArg (fun k => (k.app (op ⊤)).hom (x _ a q)) ((map_along _ _ _ (a + 1)).trans
      ((congrArg (along _ · (a + 1)) (H.germs_directImageFace q p hp j)).trans
        (along_map _ _ _ (a + 1)).symm))

/-- On each part the map to the resolutions is a map of complexes. -/
theorem blockD_rowMap (p : Fin (r + 1)) (a : ℕ) (x : H.Row p a) :
    H.rowMap p a (H.rowD p a x) = H.blockD p a (H.rowMap p a x) :=
  totalD_cochainRow x

/-- The map to the complex of the resolutions is a map of complexes. -/
theorem toSingular_pushedCoboundary (x : Sections H.pushedCochains) :
    H.toSingular (H.pushedCoboundary x) = H.singularSectionsCoboundary (H.toSingular x) := by
  funext q p a b
  have h : H.blockD p a (fun q b => H.toSingular x q p a b) q b =
      H.rowMap p a (H.rowD p a (x p a)) q b := by
    rw [blockD_rowMap]
    rfl
  rw [singularSectionsCoboundary_apply, h, toSingular_apply]
  rcases b with _ | b
  · rw [rowMap_zero, rowMap_zero, outerCoboundary_toSingular, levelCoboundary_toSingular,
      pushedCoboundary_apply, map_add, map_add, map_smul, map_smul, add_comm a q, pow_add]
    simp only [pow_zero, one_smul, add_zero, smul_add, smul_smul]
  · rw [rowMap_succ, rowMap_succ, outerCoboundary_eq_zero fun a => H.rowMap_succ p a (x p a) q b,
      levelCoboundary_eq_zero fun p' hp _ => H.rowMap_succ _ a (x _ a) q b]
    simp

end FurtherNotions.CompactifiedHypercovering

/-
Degrees of the matrix entries of chain maps between Khovanov brackets.
-/
import Canon.Lemmas.BarNatan.BracketMapHom
import Canon.Lemmas.BarNatan.Cob3Relations

/-!
# Degrees of the matrix entries of chain maps between Khovanov brackets

A morphism of `Cob3l 0` is homogeneous of degree `d` when it is an integral combination of
cobordisms of degree `d` (`BarNatan.Cob3l.homogeneous`).  This file follows homogeneity through
the matrix entries of chain maps between formal complexes over `Cob3l 0`.

* `BarNatan.bracketMap_f_mem_homogeneous`: the chain map `bracketMap` between the brackets of
  two link diagrams `X` and `Y`, built from entries between their smoothings that are
  homogeneous of degree `grade X a - grade Y a' + c`, has in every homological degree a matrix
  with entries homogeneous of degree `(n₊(X) - n₋(X)) - (n₊(Y) - n₋(Y)) + c`: the states listed
  in the homological degree `i` have height `i + n₋`, so the height cancels in the difference
  of the two grades.
* `BarNatan.Kom.comp_f_mem_homogeneous`: the entries of a composite of two chain maps with
  homogeneous entries are homogeneous, and the degrees add up.
* `BarNatan.Kom.id_f_mem_homogeneous`: the entries of an identity chain map are homogeneous of
  degree `0`.
-/

open CategoryTheory

namespace BarNatan

/-- Homogeneity of the matrix entries of a chain map is not affected by rewriting its source
and its target along equalities of complexes. -/
theorem eqToHom_comp_f_mem_homogeneous {K L K' L' : CochainComplex (Mat_ (Cob3l 0)) ℤ}
    (hK : K = K') (hL : L' = L) (f : K' ⟶ L') (d : ℤ)
    (hf : ∀ (i : ℤ) (q : (K'.X i).ι) (q' : (L'.X i).ι),
      (f.f i) q q' ∈ Cob3l.homogeneous ((K'.X i).X q).smoothing ((L'.X i).X q').smoothing d)
    (i : ℤ) (p : (K.X i).ι) (p' : (L.X i).ι) :
    ((eqToHom hK ≫ f ≫ eqToHom hL).f i) p p' ∈
      Cob3l.homogeneous ((K.X i).X p).smoothing ((L.X i).X p').smoothing d := by
  subst hK hL
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hf i p p'

/-- The matrix entries of the chain map with entries `m` between the brackets of two link
diagrams: if the entry from a state `a` to a state `a'` is homogeneous of degree
`grade X a - grade Y a' + c`, then every matrix entry of the chain map is homogeneous of degree
`(n₊(X) - n₋(X)) - (n₊(Y) - n₋(Y)) + c`. -/
theorem bracketMap_f_mem_homogeneous {X Y : OrientedTangleDiagram []}
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m) (c : ℤ)
    (h : ∀ a a', m a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a' + c))
    (i : ℤ) (p : (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X i).ι)
    (p' : (((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')).obj.X i).ι) :
    ((bracketMap X Y so so' m hm).hom.f i) p p' ∈ Cob3l.homogeneous _ _
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) + c) := by
  refine eqToHom_comp_f_mem_homogeneous (toKob_obj_khovanovBracket_obj X inferInstance so)
    (toKob_obj_khovanovBracket_obj Y inferInstance so').symm
    (cubeComplexHom _ _ inferInstance so X.numNegative inferInstance so' Y.numNegative m hm) _
    (fun j q q' => ?_) i p p'
  have hq := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so X.numNegative j q)
  have hq' := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so' Y.numNegative j q')
  have hd : LocalEquiv.grade X (cubeVertex so X.numNegative j q) -
      LocalEquiv.grade Y (cubeVertex so' Y.numNegative j q') + c =
      (X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) + c := by
    unfold LocalEquiv.grade
    rw [hq, hq']
    ring
  exact hd ▸ h (cubeVertex so X.numNegative j q) (cubeVertex so' Y.numNegative j q')

/-- The matrix entries of a composite of two chain maps with homogeneous entries are
homogeneous, and the degrees add up. -/
theorem Kom.comp_f_mem_homogeneous {Ω Ω' Ω'' : Kom (Mat_ (Cob3l 0))} (φ : Ω ⟶ Ω') (ψ : Ω' ⟶ Ω'')
    (d d' : ℤ)
    (hφ : ∀ (i : ℤ) (p : (Ω.obj.X i).ι) (p' : (Ω'.obj.X i).ι),
      (φ.hom.f i) p p' ∈ Cob3l.homogeneous ((Ω.obj.X i).X p).smoothing
        ((Ω'.obj.X i).X p').smoothing d)
    (hψ : ∀ (i : ℤ) (p : (Ω'.obj.X i).ι) (p' : (Ω''.obj.X i).ι),
      (ψ.hom.f i) p p' ∈ Cob3l.homogeneous ((Ω'.obj.X i).X p).smoothing
        ((Ω''.obj.X i).X p').smoothing d')
    (i : ℤ) (p : (Ω.obj.X i).ι) (p' : (Ω''.obj.X i).ι) :
    ((φ ≫ ψ).hom.f i) p p' ∈ Cob3l.homogeneous ((Ω.obj.X i).X p).smoothing
      ((Ω''.obj.X i).X p').smoothing (d + d') := by
  change (φ.hom.f i ≫ ψ.hom.f i) p p' ∈ _
  rw [Mat_.comp_apply]
  exact sum_mem fun q _ => Cob3l.comp_mem_homogeneous (hφ i p q) (hψ i q p')

/-- The matrix entries of an identity chain map are homogeneous of degree `0`. -/
theorem Kom.id_f_mem_homogeneous (Ω : Kom (Mat_ (Cob3l 0))) (i : ℤ) (p p' : (Ω.obj.X i).ι) :
    ((𝟙 Ω : Ω ⟶ Ω).hom.f i) p p' ∈ Cob3l.homogeneous ((Ω.obj.X i).X p).smoothing
      ((Ω.obj.X i).X p').smoothing 0 := by
  change (𝟙 (Ω.obj.X i) : _ ⟶ _) p p' ∈ _
  rw [Mat_.id_apply]
  split_ifs with h
  · subst h
    exact Cob3l.id_mem_homogeneous _
  · exact zero_mem _

end BarNatan

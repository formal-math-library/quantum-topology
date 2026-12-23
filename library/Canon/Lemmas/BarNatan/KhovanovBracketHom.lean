/-
The chain map between the Khovanov brackets beneath a morphism between the Khovanov complexes.
-/
import Canon.BarNatan.KhovanovComplex

/-!
# The chain map beneath a morphism of Khovanov complexes

A morphism between two Khovanov complexes is a chain map between the brackets whose entries are
homogeneous of the difference of the shifts of their two smoothings.  Forgetting this gives the
chain map between the brackets beneath it, with the same entries.

## Main definitions

* `BarNatan.ShiftedSmoothing.unshiftHom`: the chain map beneath a chain map between two
  complexes with shifted chain objects.
* `BarNatan.khovanovBracketHom`: the chain map between the Khovanov brackets beneath a morphism
  between the Khovanov complexes of two tangle diagrams.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

namespace ShiftedSmoothing

variable {K K' : CochainComplex (Mat_ (Cob3l k)) ℤ} {m m' : ℤ → ℤ}
  {hK : ∀ r a b, K.d r (r + 1) a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
    ((K.X (r + 1)).X b).smoothing (m r - m (r + 1))}
  {hK' : ∀ r a b, K'.d r (r + 1) a b ∈ Cob3l.homogeneous ((K'.X r).X a).smoothing
    ((K'.X (r + 1)).X b).smoothing (m' r - m' (r + 1))}

/-- The chain map beneath a chain map between two complexes of formal direct sums of smoothings
with shifted chain objects: the chain map between the complexes without the shifts that has the
same entries, taken as morphisms of `Cob³/l`. -/
noncomputable def unshiftHom (φ : shiftComplex K m hK ⟶ shiftComplex K' m' hK') : K ⟶ K' where
  f r := fun a b => (φ.f r a b).1
  comm' r r' h := by
    obtain rfl : r + 1 = r' := h
    have hd : (shiftComplex K m hK).d r (r + 1) =
        fun a b => ⟨K.d r (r + 1) a b, hK r a b⟩ := by
      exact CochainComplex.of_d (fun r => shiftObj (K.X r) (m r))
        (fun r a b => ⟨K.d r (r + 1) a b, hK r a b⟩) r
    have hd' : (shiftComplex K' m' hK').d r (r + 1) =
        fun a b => ⟨K'.d r (r + 1) a b, hK' r a b⟩ := by
      exact CochainComplex.of_d (fun r => shiftObj (K'.X r) (m' r))
        (fun r a b => ⟨K'.d r (r + 1) a b, hK' r a b⟩) r
    have h := φ.comm r (r + 1)
    rw [hd, hd'] at h
    funext a c
    have h1 := congrArg Subtype.val (congrFun (congrFun h a) c)
    exact ((AddSubgroup.val_finsetSum _ _ _).symm.trans h1).trans
      (AddSubgroup.val_finsetSum _ _ _)

/-- The entries of the chain map beneath a chain map between shifted complexes are its
entries. -/
theorem unshiftHom_f (φ : shiftComplex K m hK ⟶ shiftComplex K' m' hK') (r : ℤ)
    (a : (K.X r).ι) (b : (K'.X r).ι) : (unshiftHom φ).f r a b = (φ.f r a b).1 :=
  rfl

/-- A chain map between shifted complexes is determined by the chain map beneath it. -/
theorem unshiftHom_injective :
    Function.Injective (unshiftHom : (shiftComplex K m hK ⟶ shiftComplex K' m' hK') → _) :=
  fun φ ψ h => HomologicalComplex.hom_ext _ _ fun r => by
    funext a b
    exact Subtype.ext (congrFun (congrFun (congrArg (fun χ : K ⟶ K' => χ.f r) h) a) b)

/-- The chain map beneath an integer multiple of a chain map between shifted complexes is the
multiple of the chain map beneath it. -/
theorem unshiftHom_zsmul (n : ℤ) (φ : shiftComplex K m hK ⟶ shiftComplex K' m' hK') :
    unshiftHom (n • φ) = n • unshiftHom φ :=
  HomologicalComplex.hom_ext _ _ fun r => by
    funext a b
    rfl

/-- The chain map beneath the negative of a chain map between shifted complexes is the negative
of the chain map beneath it. -/
theorem unshiftHom_neg (φ : shiftComplex K m hK ⟶ shiftComplex K' m' hK') :
    unshiftHom (-φ) = -unshiftHom φ :=
  HomologicalComplex.hom_ext _ _ fun r => by
    funext a b
    rfl

end ShiftedSmoothing

section Bracket

variable {s : List Bool} {X Y : OrientedTangleDiagram s} {lo : LinearOrder X.Crossing}
  {so : LinearOrder X.State} {lo' : LinearOrder Y.Crossing} {so' : LinearOrder Y.State}

/-- The chain map between the Khovanov brackets of two tangle diagrams beneath a morphism
between their Khovanov complexes: the chain map with the same entries, taken as morphisms of
`Cob³/l` with the degree shifts of the smoothings forgotten. -/
noncomputable def khovanovBracketHom (φ : khovanovComplex X lo so ⟶ khovanovComplex Y lo' so') :
    (toKob s.length).obj (khovanovBracket X lo so) ⟶
      (toKob s.length).obj (khovanovBracket Y lo' so') :=
  ObjectProperty.homMk (ShiftedSmoothing.unshiftHom φ.hom)

/-- The entries of the chain map between the brackets beneath a morphism of Khovanov complexes
are the entries of the morphism. -/
theorem khovanovBracketHom_hom_f (φ : khovanovComplex X lo so ⟶ khovanovComplex Y lo' so')
    (r : ℤ) (a : (((toKob s.length).obj (khovanovBracket X lo so)).obj.X r).ι)
    (b : (((toKob s.length).obj (khovanovBracket Y lo' so')).obj.X r).ι) :
    (khovanovBracketHom φ).hom.f r a b = (φ.hom.f r a b).1 :=
  rfl

/-- **A morphism of Khovanov complexes has degree `0`.**  Every entry of the chain map between
the brackets beneath a morphism between the Khovanov complexes of two tangle diagrams is
homogeneous of the difference `(n₊ - n₋) - (n₊' - n₋')` of the quantum shifts of the two
brackets, in every homological degree. -/
theorem khovanovBracketHom_f_mem_homogeneous
    (φ : khovanovComplex X lo so ⟶ khovanovComplex Y lo' so') (r : ℤ)
    (a : (((toKob s.length).obj (khovanovBracket X lo so)).obj.X r).ι)
    (b : (((toKob s.length).obj (khovanovBracket Y lo' so')).obj.X r).ι) :
    (khovanovBracketHom φ).hom.f r a b ∈ Cob3l.homogeneous _ _
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative)) := by
  have e : (X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) =
      r + X.numPositive - X.numNegative - (r + Y.numPositive - Y.numNegative) := by
    ring
  rw [e]
  exact (φ.hom.f r a b).2

/-- A morphism between two Khovanov complexes is determined by the chain map between the
brackets beneath it. -/
theorem khovanovBracketHom_injective :
    Function.Injective (khovanovBracketHom :
      (khovanovComplex X lo so ⟶ khovanovComplex Y lo' so') → _) :=
  fun _ _ h => ObjectProperty.hom_ext _
    (ShiftedSmoothing.unshiftHom_injective (congrArg (fun χ => χ.hom) h))

/-- The chain map beneath an integer multiple of a morphism of Khovanov complexes is the
multiple of the chain map beneath the morphism. -/
theorem khovanovBracketHom_zsmul (n : ℤ)
    (φ : khovanovComplex X lo so ⟶ khovanovComplex Y lo' so') :
    khovanovBracketHom (n • φ) = n • khovanovBracketHom φ :=
  ObjectProperty.hom_ext _ (ShiftedSmoothing.unshiftHom_zsmul n φ.hom)

/-- The chain map beneath the negative of a morphism of Khovanov complexes is the negative of
the chain map beneath the morphism. -/
theorem khovanovBracketHom_neg (φ : khovanovComplex X lo so ⟶ khovanovComplex Y lo' so') :
    khovanovBracketHom (-φ) = -khovanovBracketHom φ :=
  ObjectProperty.hom_ext _ (ShiftedSmoothing.unshiftHom_neg φ.hom)

end Bracket

end BarNatan

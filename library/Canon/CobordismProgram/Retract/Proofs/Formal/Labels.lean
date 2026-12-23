import Canon.CobordismProgram.Retract.Proofs.Formal.Rows

/-!
# Two labels with the first collapsed

In the diagram of two labels over an arrow, with the whole first label and the source of the
second collapsed, the second label and the union of the two have the same composite with the map
that forgets the first label, and the second is an equivalence.  So a map out of this diagram
which sees the second label as an equivalence sees the union as one.

## Main definitions

* `CobordismProgram.Retract.labelMap n f a`: the maps of rows of a map of labels.
* `CobordismProgram.Retract.pointedPair n`: two labels over an arrow, collapsed.
* `CobordismProgram.Retract.pairSecond n`, `pairUnion n`: the second label and the union.

## Main results

* `CobordismProgram.Retract.isEquivFor_pairUnion`: from the second label to the union.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable {n : ℕ} {r r' r'' : ℕ} {a b : SimplexCategory}

/-- The map of rows of a map of labels. -/
def labelMap (n : ℕ) (f : @Quiver.Hom SegalGamma _ r r') (a : SimplexCategory) :
    row n r' a ⟶ row n r a :=
  corepMap (show rowIndex n r a ⟶ rowIndex n r' a from (f, 𝟙 _))

/-- Maps of labels compose. -/
theorem labelMap_comp (f : @Quiver.Hom SegalGamma _ r r') (f' : @Quiver.Hom SegalGamma _ r' r'') :
    labelMap n f' a ≫ labelMap n f a = labelMap n (f ≫ f') a := by
  ext d l x
  exact Prod.ext (Category.assoc f f' _).symm
    ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _).symm))

/-- The map of an identity of labels. -/
theorem labelMap_id : labelMap n (r := r) (@CategoryStruct.id SegalGamma _ r) a = 𝟙 _ := by
  ext d l x
  exact Prod.ext (Category.id_comp _) (Category.id_comp _)

/-- Maps of labels commute with those of entries. -/
theorem labelMap_rowMap (f : @Quiver.Hom SegalGamma _ r r') (g : a ⟶ b) :
    labelMap n f a ≫ rowMap n r g = rowMap n r' g ≫ labelMap n f b := by
  ext d l x
  refine Prod.ext ?_ ?_
  · exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  · exact ((congrArg (_ ≫ ·) (Category.id_comp _))).trans (Category.id_comp _).symm

/-- The first of two labels. -/
abbrev firstLabel (n : ℕ) (a : SimplexCategory) : row n 1 a ⟶ row n 2 a :=
  labelMap n (SegalGamma.segalMorphism 2 0) a

/-- The second of two labels. -/
abbrev secondLabel (n : ℕ) (a : SimplexCategory) : row n 1 a ⟶ row n 2 a :=
  labelMap n (SegalGamma.segalMorphism 2 1) a

instance : Mono (firstLabel n a) :=
  mono_of_mono_fac (show firstLabel n a ≫ labelMap n (SegalGamma.ofFun (m' := 2) ![1]) a = 𝟙 _ by
    rw [labelMap_comp, ← labelMap_id]
    exact congrArg (labelMap n · a) (SegalGamma.hom_ext (by decide)))

/-- Two labels with the first collapsed. -/
abbrev collapsedPair (n : ℕ) (a : SimplexCategory) : Diagram (n + 1) := collapse (firstLabel n a)

/-- The second label, there. -/
def secondIn (n : ℕ) (a : SimplexCategory) : row n 1 a ⟶ collapsedPair n a :=
  secondLabel n a ≫ pushout.inl _ _

/-- The union of both labels, there. -/
def unionIn (n : ℕ) (a : SimplexCategory) : row n 1 a ⟶ collapsedPair n a :=
  labelMap n (SegalGamma.ofFun (m' := 1) ![1, 1]) a ≫ pushout.inl _ _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- **The second label is an equivalence.** -/
theorem isEquivFor_secondIn (hC : IsTarget C) : IsEquivFor C (secondIn n a) := by
  let X : Fin 2 → Diagram (n + 1) := fun _ => row n 1 a
  let i₀ : row n 1 a ⟶ sigmaDiagram X := sigmaι (X := X) 0
  have hi₀ : i₀ ≫ sigmaDesc (X := X) (fun _ => 𝟙 (row n 1 a)) = 𝟙 (row n 1 a) := rfl
  have : Mono i₀ := mono_of_mono_fac hi₀
  let E := Sub.empty (point (n + 1))
  let toRow : E.toDiagram ⟶ row n 1 a :=
    { app := fun d =>
        { app := fun l => ↾fun x => x.2.elim
          naturality := fun l l' f => by ext x; exact x.2.elim }
      naturality := fun d d' f => by ext l x; exact x.2.elim }
  let sq := IsPushout.of_hasPushout E.ι toRow
  have hE : IsLocal (pushout.inr E.ι toRow) :=
    IsLocal.of_isPushout sq.flip (isLocal_empty_corep _)
  have hemp : ∀ {Z : Diagram (n + 1)} (f g : E.toDiagram ⟶ Z), f = g := fun f g => by
    ext d l x
    exact x.2.elim
  let u : pushout E.ι toRow ⟶ collapse i₀ :=
    pushout.desc (pushout.inr _ _) (sigmaι (X := X) 1 ≫ pushout.inl _ _) (hemp _ _)
  let v₀ : sigmaDiagram X ⟶ pushout E.ι toRow :=
    sigmaDesc (Fin.cases (toPoint _ ≫ pushout.inl _ _) fun _ => pushout.inr _ _)
  have hv₀ : i₀ ≫ v₀ = toPoint _ ≫ pushout.inl _ _ := rfl
  have hv₁ : sigmaι (X := X) 1 ≫ v₀ = pushout.inr _ _ := rfl
  let v : collapse i₀ ⟶ pushout E.ι toRow := pushout.desc v₀ (pushout.inl _ _) hv₀
  have hvl : pushout.inl i₀ (toPoint _) ≫ v = v₀ := pushout.inl_desc _ _ _
  have hvr : pushout.inr i₀ (toPoint _) ≫ v = pushout.inl _ _ := pushout.inr_desc _ _ _
  have hul : pushout.inl E.ι toRow ≫ u = pushout.inr _ _ := pushout.inl_desc _ _ _
  have hur : pushout.inr E.ι toRow ≫ u = sigmaι (X := X) 1 ≫ pushout.inl _ _ :=
    pushout.inr_desc _ _ _
  have huv : u ≫ v = 𝟙 _ := pushout.hom_ext
    (by rw [← Category.assoc, hul, hvr, Category.comp_id])
    (by rw [← Category.assoc, hur, Category.assoc, hvl, hv₁, Category.comp_id])
  have hvu : v ≫ u = 𝟙 _ := collapse_hom_ext
    (by
      rw [← Category.assoc, hvl, Category.comp_id]
      refine sigma_hom_ext fun β => ?_
      fin_cases β
      · show i₀ ≫ v₀ ≫ u = i₀ ≫ pushout.inl _ _
        rw [← Category.assoc, hv₀, Category.assoc, hul, pushout.condition]
      · show sigmaι (X := X) 1 ≫ v₀ ≫ u = sigmaι (X := X) 1 ≫ pushout.inl _ _
        rw [← Category.assoc, hv₁, hur])
    (by rw [← Category.assoc, hvr, hul, Category.comp_id])
  have : IsIso u := ⟨v, huv, hvu⟩
  let seg : sigmaDiagram X ⟶ row n 2 a :=
    sigmaDesc fun β => labelMap n (SegalGamma.segalMorphism 2 β) a
  have hseg : IsLocal seg := isLocal_sigmaDesc_segal 2 _
  have hw : i₀ ≫ seg = 𝟙 _ ≫ firstLabel n a := (Category.id_comp _).symm
  have e : secondIn n a = pushout.inr E.ι toRow ≫ u ≫ collapseMap (𝟙 _) seg hw := by
    rw [← Category.assoc, hur, Category.assoc, inl_collapseMap, ← Category.assoc, secondIn]
    rfl
  exact e ▸ (IsEquivFor.of_isLocal hE hC).comp ((IsEquivFor.of_isLocal (isLocal_of_isIso u) hC).comp
    (IsEquivFor.collapse_map hC hw (.of_isLocal (isLocal_of_isIso _) hC) (.of_isLocal hseg hC)))

/-- The sources of two labels with the first collapsed. -/
def pairSource (n : ℕ) : collapsedPair n ⦋0⦌ ⟶ collapsedPair n ⦋1⦌ :=
  collapseMap (rowMap n 1 sourceEnd) (rowMap n 2 sourceEnd) (labelMap_rowMap _ _)

instance : Mono (pairSource n) := by
  have h : pairSource n ≫ collapseMap (rowMap n 1 arrowEnd) (rowMap n 2 arrowEnd)
      (labelMap_rowMap _ _) = 𝟙 _ := by
    rw [pairSource]
    exact collapseMap_comp_eq_id _ _ ((rowMap_comp _ _).trans
      ((congrArg (rowMap n 2) (by decide)).trans (rowMap_id _)))
  exact mono_of_mono_fac h

/-- Two labels over an arrow, the first and the source of the second collapsed. -/
abbrev pointedPair (n : ℕ) : Diagram (n + 1) := collapse (pairSource n)

/-- The sources commute with the second label. -/
theorem rowMap_secondIn :
    rowMap n 1 sourceEnd ≫ secondIn n ⦋1⦌ = secondIn n ⦋0⦌ ≫ pairSource n := by
  rw [secondIn, secondIn, pairSource, ← Category.assoc, ← labelMap_rowMap, Category.assoc,
    Category.assoc, inl_collapseMap]

/-- The sources commute with the union. -/
theorem rowMap_unionIn :
    rowMap n 1 sourceEnd ≫ unionIn n ⦋1⦌ = unionIn n ⦋0⦌ ≫ pairSource n := by
  rw [unionIn, unionIn, pairSource, ← Category.assoc, ← labelMap_rowMap, Category.assoc,
    Category.assoc, inl_collapseMap]

/-- The second label. -/
def pairSecond (n : ℕ) : pointedArrow n ⟶ pointedPair n :=
  collapseMap (secondIn n _) (secondIn n _) rowMap_secondIn

/-- The union of the labels. -/
def pairUnion (n : ℕ) : pointedArrow n ⟶ pointedPair n :=
  collapseMap (unionIn n _) (unionIn n _) rowMap_unionIn

/-- The second label with the first forgotten. -/
def forgetFirst (n : ℕ) (a : SimplexCategory) : collapsedPair n a ⟶ collapsedPair n a :=
  collapseMap (labelMap n (SegalGamma.ofFun (m' := 1) ![0]) a)
    (labelMap n (SegalGamma.ofFun (m' := 2) ![0, 2]) a) (by
      rw [labelMap_comp, labelMap_comp]
      exact congrArg (labelMap n · a) (SegalGamma.hom_ext (by decide)))

/-- It keeps the second label. -/
theorem secondIn_forgetFirst : secondIn n a ≫ forgetFirst n a = secondIn n a := by
  rw [secondIn, forgetFirst, Category.assoc, inl_collapseMap, ← Category.assoc, labelMap_comp]
  exact congrArg (labelMap n · a ≫ _) (SegalGamma.hom_ext (by decide))

/-- It sends the union to the second label. -/
theorem unionIn_forgetFirst : unionIn n a ≫ forgetFirst n a = secondIn n a := by
  rw [unionIn, secondIn, forgetFirst, Category.assoc, inl_collapseMap, ← Category.assoc,
    labelMap_comp]
  exact congrArg (labelMap n · a ≫ _) (SegalGamma.hom_ext (by decide))

/-- A map which sees the second label as an equivalence sees the union as one. -/
theorem isEquivFor_pairUnion (hC : IsTarget C) {Q : Diagram (n + 1)} {σ : pointedPair n ⟶ Q}
    (h : IsEquivFor C (pairSecond n ≫ σ)) : IsEquivFor C (pairUnion n ≫ σ) := by
  have hw : pairSource n ≫ forgetFirst n _ = forgetFirst n _ ≫ pairSource n := by
    refine collapse_hom_ext ?_ ?_
    · rw [pairSource, forgetFirst, forgetFirst, ← Category.assoc, ← Category.assoc, inl_collapseMap,
        inl_collapseMap, Category.assoc, Category.assoc, inl_collapseMap, inl_collapseMap,
        ← Category.assoc, ← Category.assoc, labelMap_rowMap]
    · simp only [pairSource, forgetFirst, ← Category.assoc, inr_collapseMap]
  let s : pointedPair n ⟶ pointedPair n := collapseMap (forgetFirst n _) (forgetFirst n _) hw
  have key : ∀ (x : ∀ a, row n 1 a ⟶ collapsedPair n a) (wx : rowMap n 1 sourceEnd ≫ x ⦋1⦌ =
      x ⦋0⦌ ≫ pairSource n), (∀ a, x a ≫ forgetFirst n a = secondIn n a) →
      collapseMap (x _) (x _) wx ≫ s = pairSecond n := by
    intro x wx hx
    refine collapse_hom_ext ?_ ?_
    · rw [pairSecond, ← Category.assoc, inl_collapseMap, Category.assoc, inl_collapseMap,
        ← Category.assoc, hx, inl_collapseMap]
    · rw [pairSecond, ← Category.assoc, inr_collapseMap, inr_collapseMap, inr_collapseMap]
  have hd : IsEquivFor C (pairSecond n) :=
    IsEquivFor.collapse_map hC rowMap_secondIn (isEquivFor_secondIn hC) (isEquivFor_secondIn hC)
  have e₁ : pairSecond n ≫ s = pairSecond n := key _ rowMap_secondIn fun _ => secondIn_forgetFirst
  have e₂ : pairUnion n ≫ s = pairSecond n := key _ rowMap_unionIn fun _ => unionIn_forgetFirst
  exact IsEquivFor.of_fork hd (e₁.symm ▸ hd) (e₁.trans e₂.symm) h

end CobordismProgram.Retract

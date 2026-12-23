import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPoints

/-!
# Forms on a product of two simplices

The algebra `(S ⊗ Ω(Δᵈ)) ⊗ Ω(Δᵉ)` is functorial in both simplices, and exchanging them is an
isomorphism of dg algebras, as the tensor product is the coproduct. The cycles of degree zero
are simplicial abelian groups in each variable.

* `DerivedGeometry.biForms S d e`, with `DerivedGeometry.biFormsSwap`.
* `DerivedGeometry.biCycles S d e`: the cycles of degree zero, with the restrictions
  `DerivedGeometry.restrictFst`, `DerivedGeometry.restrictSnd` and the exchange
  `DerivedGeometry.biCyclesSwap`.
* `DerivedGeometry.fstCyclesGroup`, `DerivedGeometry.sndCyclesGroup`: the simplicial groups.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k)

/-- The forms on `Δᵈ × Δᵉ` with coefficients in `S`. -/
abbrev biForms (d e : SimplexCategoryᵒᵖ) : CommDGAlgCat.{u} k :=
  (tensorForms ((tensorForms S).obj d)).obj e

/-- The exchange of the two simplices. -/
def biFormsSwap (d e : SimplexCategoryᵒᵖ) : biForms S d e ⟶ biForms S e d :=
  descForms (descForms (constants S e ≫ constants ((tensorForms S).obj e) d)
      ((formsIncl ((tensorForms S).obj e)).app d))
    ((formsIncl S).app e ≫ constants ((tensorForms S).obj e) d)

variable {S}

theorem biFormsSwap_biFormsSwap (d e : SimplexCategoryᵒᵖ) :
    biFormsSwap S d e ≫ biFormsSwap S e d = 𝟙 _ := by
  rw [biFormsSwap, biFormsSwap]
  refine tensorForms_hom_ext (tensorForms_hom_ext ?_ ?_) ?_
  · rw [constants_descForms_assoc, constants_descForms_assoc, Category.assoc, constants_descForms,
      constants_descForms, Category.comp_id]
  · rw [constants_descForms_assoc, formsIncl_descForms_assoc, formsIncl_descForms,
      Category.comp_id]
  · rw [formsIncl_descForms_assoc, Category.assoc, constants_descForms, formsIncl_descForms,
      Category.comp_id]

/-- The exchange takes a restriction in the first simplex to one in the second. -/
theorem biFormsSwap_naturality {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (e : SimplexCategoryᵒᵖ) :
    (tensorFormsHom ((tensorForms S).map θ)).app e ≫ biFormsSwap S d' e =
      biFormsSwap S d e ≫ (tensorForms ((tensorForms S).obj e)).map θ := by
  rw [biFormsSwap, biFormsSwap]
  refine tensorForms_hom_ext (tensorForms_hom_ext ?_ ?_) ?_
  · rw [reassoc_of% constants_tensorFormsHom, constants_descForms, constants_map_assoc,
      constants_descForms_assoc, constants_descForms, constants_descForms_assoc, Category.assoc,
      constants_map]
  · rw [reassoc_of% constants_tensorFormsHom, constants_descForms, ← NatTrans.naturality_assoc,
      constants_descForms_assoc, formsIncl_descForms, formsIncl_descForms_assoc,
      ← NatTrans.naturality]
  · rw [reassoc_of% formsIncl_tensorFormsHom, formsIncl_descForms, formsIncl_descForms_assoc,
      Category.assoc, constants_map]

variable (S)

/-- The cycles of degree zero of the forms on `Δᵈ × Δᵉ`. -/
abbrev biCycles (d e : SimplexCategoryᵒᵖ) : CommAlgCat.{u} k :=
  (cycleAlgebra ((tensorForms S).obj d)).obj e

variable {S}

/-- Restriction of cycles in the first simplex. -/
abbrev restrictFst {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (e : SimplexCategoryᵒᵖ) :
    biCycles S d e →ₐ[k] biCycles S d' e :=
  ((cycleAlgebraMap ((tensorForms S).map θ)).app e).hom

/-- Restriction of cycles in the second simplex. -/
abbrev restrictSnd (d : SimplexCategoryᵒᵖ) {e e' : SimplexCategoryᵒᵖ} (θ : e ⟶ e') :
    biCycles S d e →ₐ[k] biCycles S d e' :=
  ((cycleAlgebra ((tensorForms S).obj d)).map θ).hom

theorem restrictFst_id (d e : SimplexCategoryᵒᵖ) :
    restrictFst (S := S) (𝟙 d) e = AlgHom.id k _ := by
  rw [restrictFst, (tensorForms S).map_id, cycleAlgebraMap_id]
  rfl

theorem restrictFst_comp {d d' d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (θ' : d' ⟶ d'')
    (e : SimplexCategoryᵒᵖ) (z : biCycles S d e) :
    restrictFst (θ ≫ θ') e z = restrictFst θ' e (restrictFst θ e z) := by
  rw [restrictFst, (tensorForms S).map_comp, cycleAlgebraMap_comp]
  rfl

theorem restrictSnd_comp (d : SimplexCategoryᵒᵖ) {e e' e'' : SimplexCategoryᵒᵖ} (θ : e ⟶ e')
    (θ' : e' ⟶ e'') (z : biCycles S d e) :
    restrictSnd d (θ ≫ θ') z = restrictSnd d θ' (restrictSnd d θ z) := by
  rw [restrictSnd, (cycleAlgebra ((tensorForms S).obj d)).map_comp]
  rfl

/-- Restrictions in the two simplices commute. -/
theorem restrictFst_restrictSnd {d d' e e' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (φ : e ⟶ e')
    (z : biCycles S d e) :
    restrictFst θ e' (restrictSnd d φ z) = restrictSnd d' φ (restrictFst θ e z) :=
  ConcreteCategory.congr_hom ((cycleAlgebraMap ((tensorForms S).map θ)).naturality φ) z

variable (S)

/-- The exchange of the two simplices on cycles. -/
def biCyclesSwap (d e : SimplexCategoryᵒᵖ) : biCycles S d e →ₐ[k] biCycles S e d :=
  CommDGAlgCat.zeroCyclesMap (biFormsSwap S d e)

variable {S}

theorem biCyclesSwap_biCyclesSwap (d e : SimplexCategoryᵒᵖ) (z : biCycles S d e) :
    biCyclesSwap S e d (biCyclesSwap S d e z) = z :=
  Subtype.ext (congrArg (fun f : biForms S d e ⟶ biForms S d e => f.hom.toAlgHom z.1)
    (biFormsSwap_biFormsSwap d e))

theorem biCyclesSwap_restrictFst {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (e : SimplexCategoryᵒᵖ)
    (z : biCycles S d e) :
    biCyclesSwap S d' e (restrictFst θ e z) = restrictSnd e θ (biCyclesSwap S d e z) :=
  Subtype.ext (congrArg (fun f : biForms S d e ⟶ biForms S e d' => f.hom.toAlgHom z.1)
    (biFormsSwap_naturality θ e))

theorem biCyclesSwap_restrictSnd {d e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e')
    (z : biCycles S d e) :
    biCyclesSwap S d e' (restrictSnd d φ z) = restrictFst φ d (biCyclesSwap S d e z) := by
  have h := biCyclesSwap_restrictFst φ d (biCyclesSwap S d e z)
  rw [biCyclesSwap_biCyclesSwap] at h
  rw [← h, biCyclesSwap_biCyclesSwap]

variable (S)

/-- The cycles, as a simplicial abelian group in the first simplex. -/
def fstCyclesGroup (e : SimplexCategoryᵒᵖ) : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (biCycles S d e)
  map θ := AddCommGrpCat.ofHom (restrictFst θ e).toRingHom.toAddMonoidHom
  map_id d := by
    ext z
    exact AlgHom.congr_fun (restrictFst_id d e) z
  map_comp θ θ' := by
    ext z
    exact restrictFst_comp θ θ' e z

/-- The cycles, as a simplicial abelian group in the second simplex. -/
def sndCyclesGroup (d : SimplexCategoryᵒᵖ) : SimplicialObject AddCommGrpCat.{u} where
  obj e := AddCommGrpCat.of (biCycles S d e)
  map φ := AddCommGrpCat.ofHom (restrictSnd d φ).toRingHom.toAddMonoidHom
  map_id e := by
    ext z
    exact ConcreteCategory.congr_hom ((cycleAlgebra ((tensorForms S).obj d)).map_id e) z
  map_comp φ φ' := by
    ext z
    exact restrictSnd_comp d φ φ' z

end DerivedGeometry

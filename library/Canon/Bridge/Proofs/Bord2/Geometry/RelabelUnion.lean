/-
Structure relabellings of disjoint unions as maps of unions of slabs.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelSquare
import Canon.Bridge.Proofs.Bord2.Geometry.Union
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Companions.Comparison
import Canon.Lemmas.Bicategory.Companions.Squares

/-!
# Structure relabellings and unions of slabs

Rebracketing, exchanging and dropping an empty summand move the places of the points and keep
time, so their maps of slabs rebracket, exchange and drop the summands of the union of slabs.  The
images of their squares are the squares of the companion system on these maps.

## Main results

* `Bridge.Bord2.isSquare_relabellingSquare`: the image of the square of a relabelling is a square.
* `Bridge.Bord2.relabelSlab_associator`, `relabelSlab_braiding`, `relabelSlab_leftUnitor`,
  `relabelSlab_rightUnitor`: the maps of slabs.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold MooreBordism BordismPoints Oriented Oriented.CobBicat

section Slabs

variable {ε : Type} [InvolutiveNeg ε] {X X' X'' Y Y' Y'' : BordismPoints ε}

/-- A relabelling which only moves the places of points does so on the slab. -/
theorem slabVal_relabelSlab_position {M : MooreBordism X Y} {N : MooreBordism X' Y'}
    (φ : M.Relabelling N) (p : BordismAmbient → BordismAmbient)
    (hp : ∀ q ∈ M.toSubmanifold.carrier, φ.toFun q = (q.1, p q.2)) (k : Slab M) :
    slabVal (relabelSlab φ k) = ((slabVal k).1, p (slabVal k).2) := by
  obtain ⟨E, hE⟩ := exists_isNormaliser (M.length + 1)
  rw [slabVal_relabelSlab φ k hE le_rfl, relabelMap_slabVal φ hE le_rfl]
  exact congrArg (fun q => ((slabVal k).1, Prod.snd q))
    (hp _ (lineMap_symm_slabVal_mem hE le_rfl k))

/-- The slab of the identity of no points is empty. -/
instance isEmpty_slab_id_empty :
    IsEmpty (Slab (MooreBordism.id (BordismPoints.empty (ε := ε)))) :=
  ⟨fun k => by
    obtain ⟨E, hE⟩ :=
      exists_isNormaliser ((MooreBordism.id (BordismPoints.empty (ε := ε))).length + 1)
    exact (lineMap_symm_slabVal_mem hE le_rfl k).2⟩

variable (M : MooreBordism X Y) (M' : MooreBordism X' Y') (M'' : MooreBordism X'' Y'')

/-- Rebracketing of Moore bordisms rebrackets the union of the slabs. -/
theorem relabelSlab_associator (x : (Slab M ⊕ Slab M') ⊕ Slab M'') :
    relabelSlab (Relabelling.associator M M' M'')
        (slabUnion (M.disjUnion M') M'' (Sum.map (slabUnion M M') id x)) =
      slabUnion M (M'.disjUnion M'')
        (Sum.map id (slabUnion M' M'') (Equiv.sumAssoc _ _ _ x)) := by
  refine isSmoothDomain_slabVal.injective
    ((slabVal_relabelSlab_position _ pointTags.assocMap (fun _ _ => rfl) _).trans ?_)
  rcases x with (z | z) | z
  · refine (congrArg (fun q => (q.1, pointTags.assocMap q.2))
      ((slabVal_slabUnion_inl _ _ _).trans (congrArg _ (slabVal_slabUnion_inl M M' z)))).trans ?_
    refine Eq.trans ?_ (slabVal_slabUnion_inl M _ z).symm
    exact Prod.ext rfl ((pointTags.desc_left _ _ _).trans (pointTags.desc_left _ _ _))
  · refine (congrArg (fun q => (q.1, pointTags.assocMap q.2))
      ((slabVal_slabUnion_inl _ _ _).trans (congrArg _ (slabVal_slabUnion_inr M M' z)))).trans ?_
    refine Eq.trans ?_ ((slabVal_slabUnion_inr _ _ _).trans
      (congrArg _ (slabVal_slabUnion_inl M' M'' z))).symm
    exact Prod.ext rfl ((pointTags.desc_left _ _ _).trans (pointTags.desc_right _ _ _))
  · refine (congrArg (fun q => (q.1, pointTags.assocMap q.2))
      (slabVal_slabUnion_inr _ M'' z)).trans ?_
    refine Eq.trans ?_ ((slabVal_slabUnion_inr _ _ _).trans
      (congrArg _ (slabVal_slabUnion_inr M' M'' z))).symm
    exact Prod.ext rfl (pointTags.desc_right _ _ _)

/-- The exchange of Moore bordisms exchanges the slabs. -/
theorem relabelSlab_braiding (x : Slab M ⊕ Slab M') :
    relabelSlab (Relabelling.braiding M M') (slabUnion M M' x) = slabUnion M' M x.swap := by
  refine isSmoothDomain_slabVal.injective
    ((slabVal_relabelSlab_position _ pointTags.braidMap (fun _ _ => rfl) _).trans ?_)
  rcases x with z | z
  · refine (congrArg (fun q => (q.1, pointTags.braidMap q.2))
      (slabVal_slabUnion_inl M M' z)).trans ?_
    refine Eq.trans ?_ (slabVal_slabUnion_inr M' M z).symm
    exact Prod.ext rfl (pointTags.desc_left _ _ _)
  · refine (congrArg (fun q => (q.1, pointTags.braidMap q.2))
      (slabVal_slabUnion_inr M M' z)).trans ?_
    refine Eq.trans ?_ (slabVal_slabUnion_inl M' M z).symm
    exact Prod.ext rfl (pointTags.desc_right _ _ _)

/-- Dropping an empty Moore bordism on the left drops its empty slab. -/
theorem relabelSlab_leftUnitor (z : Slab M) :
    relabelSlab (Relabelling.leftUnitor M)
        (slabUnion (MooreBordism.id BordismPoints.empty) M (Sum.inr z)) = z := by
  refine isSmoothDomain_slabVal.injective
    ((slabVal_relabelSlab_position _ (pointTags.desc id id) (fun _ _ => rfl) _).trans ?_)
  refine (congrArg (fun q => (q.1, pointTags.desc id id q.2))
    (slabVal_slabUnion_inr _ M z)).trans ?_
  exact Prod.ext rfl (pointTags.desc_right _ _ _)

/-- Adding an empty Moore bordism on the right adds its empty slab. -/
theorem relabelSlab_rightUnitor (z : Slab M) :
    relabelSlab (Relabelling.rightUnitor M) z =
      slabUnion M (MooreBordism.id BordismPoints.empty) (Sum.inl z) := by
  refine isSmoothDomain_slabVal.injective
    ((slabVal_relabelSlab_position _ pointTags.left.toFun (fun _ _ => rfl) _).trans ?_)
  exact (slabVal_slabUnion_inl M _ z).symm

end Slabs

variable {X X' Y Y' : BordismPoints ℤˣ} {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The image of the square of a relabelling is the square on its map of slabs. -/
theorem isSquare_relabellingSquare (φ : Relabelling f g) (e : X.DiffeoRep Y)
    (e' : X'.DiffeoRep Y') (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun X'.toSubmanifold.carrier) :
    (companions 0).IsSquare (mx := markedSlab (arcsHom e)) (mx' := markedSlab (arcsHom e'))
      (BicatSquare.mapPseudofunctor orientedSlabFunctor (relabellingSquare φ e e' h h') :
        slabHom f ≫ slabHom (arcsHom e') ≅ slabHom (arcsHom e) ≫ slabHom g)
      (relabelSlab φ) := by
  refine ⟨isCellMap_relabelSlab_of_eqOn φ h h', ?_⟩
  change ((slabCompIso f (arcsHom e')).inv ≫ slabMap₂ (relabellingSquare φ e e' h h').hom ≫
      (slabCompIso (arcsHom e) g).hom) ≫ (arcsSlabIso e).hom ▷ slabHom g =
    slabHom f ◁ (arcsSlabIso e').hom ≫ (cell (repTight e) (repTight e')
      (squareDiffeo (isCellMap_relabelSlab_of_eqOn φ h h'))).hom
  rw [slabMap₂_relabellingSquare]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun t => _ ≫ t) ((congrArg (fun t => _ ≫ t) (inv_hom_whiskerRight _ _)).trans
    (Category.comp_id _))

end Bridge.Bord2

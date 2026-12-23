import Canon.Bridge.Proofs.FactorizationHomology.Products.Segal
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardImage
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.UniversalEdges

/-!
# The disk algebra of comodules

The comodules over a commutative Hopf algebra over a field, with the symmetry and the trivial
twist, are the value of an algebra over the oriented disks: a family of unions of planes goes to
the representations of the powers of the group indexed by the planes, a coCartesian edge has
bijective fibres of planes and goes to a morphism with universal coordinates.

* `FactorizationHomology.Bridge.isDiskAlgebra_comodDisk`: the map is an algebra over the disks;
* `exists_isDiskAlgebraOf_comod`: the algebra of the comodules.
-/

universe w

open CategoryTheory Simplicial Opposite PrTensor PrTensor.PrOp.Fam
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

/-- Maps to a nerve that agree on edges are equal. -/
theorem nerve_hom_ext_edges {C : Type (w + 2)} [Category.{0} C] {K : SSet.{w + 2}}
    {f g : K ⟶ nerve C} (h : ∀ e : K _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  ext d s
  have key : ∀ {i j : Fin (d.unop.len + 1)} (hij : i ≤ j),
      (nerve C).map (SimplexCategory.mkOfLe i j hij).op (f.app d s) =
        (nerve C).map (SimplexCategory.mkOfLe i j hij).op (g.app d s) := fun {i j} hij =>
    (NatTrans.naturality_apply f _ s).symm.trans ((h _).trans (NatTrans.naturality_apply g _ s))
  refine CategoryTheory.Functor.ext
    (fun i => congrArg (fun G : ComposableArrows C 1 => G.obj 0) (key (le_refl i))) fun i j u => ?_
  exact Functor.congr_hom (key (leOfHom u)) (homOfLE (Fin.zero_le (1 : Fin 2)))

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- The value of the disks at an edge. -/
theorem diskTag_edge {X Y : PlaneFam.{w}} (F : X.1 ⟶ Y.1)
    (hF : edge F ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌)) :
    diskTag.{w}.app (op ⦋1⦌) (⟨edge F, hF⟩ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋1⦌) =
      ComposableArrows.mk₁ (tagMap F) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg tagMap (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{w + 1} 1 ⋙ ComposableArrows.mk₁ F) ⟨0⟩ ⟨1⟩ (Fin.zero_le _))

/-- Maps of pointed sets that differ by renumbering give equal edges. -/
theorem mk₁_finPtd_eq {a b a' b' : ℕ} (α : Fin a → Option (Fin b)) (β : Fin a' → Option (Fin b'))
    (ha : a = a') (hb : b = b') (h : ∀ i, α i = (β (Fin.cast ha i)).map (Fin.cast hb.symm)) :
    ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} a) (X₁ := FinPtd.of b) α =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} a') (X₁ := FinPtd.of b') β := by
  subst ha hb
  obtain rfl : α = β := funext fun i => (h i).trans (by simp)
  rfl

theorem card_stdValue : ∀ a : Tagged.{w}, (stdValue k H a).1 = (tagComp a).card :=
  fun a => match a with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

theorem index_stdTo (a : Tagged.{w}) (i : Fin (stdValue k H a).1) :
    Hom.index (stdTo k H a) i = some (Fin.cast (card_stdValue k H a) i) := by
  rcases a with X | n <;> rfl

theorem index_stdBack (a : Tagged.{w}) (i : Fin (tagComp a).card) :
    Hom.index (stdBack k H a) i = some (Fin.cast (card_stdValue k H a).symm i) := by
  rcases a with X | n <;> rfl

/-- The map of indices of the tensor functor chosen at a morphism. -/
theorem index_stdStrict {a b : Tagged.{w}} (M : a ⟶ b) (i : Fin (stdValue k H a).1) :
    Hom.index (stdStrict k H M).1 i =
      (M.hom.index (Fin.cast (card_stdValue k H a) i)).map
        (Fin.cast (card_stdValue k H b).symm) := by
  have h : Hom.index (stdStrict k H M).1 =
      Hom.index (stdTo k H a ≫ repHom k H M.hom ≫ stdBack k H b) :=
    funext fun i => congrFun (stdStrict k H M).2.2 (some i)
  rw [h, Hom.index_comp]
  refine (congrArg (Option.bind · _) (index_stdTo k H a i)).trans ?_
  refine (Hom.index_comp _ _ _).trans ?_
  change (M.hom.index (Fin.cast (card_stdValue k H a) i)).bind _ = _
  cases M.hom.index (Fin.cast (card_stdValue k H a) i) with
  | none => rfl
  | some j => exact index_stdBack k H b j

/-- The value of the map at an edge of the disks. -/
theorem comodDisk_edge {X Y : PlaneFam.{w}} (F : X.1 ⟶ Y.1)
    (hF : edge F ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌)) :
    (comodDisk k H).app (op ⦋1⦌) ⟨edge F, hF⟩ = PrOp.edge (stdStrict k H (tagMap F)).1 :=
  (comodDisk_app k H _).trans ((congrArg _ (diskTag_edge F hF)).trans
    ((stdPseudo k H).toHom_app_mk₁ (stdChoice k H) (tagMap F)))

/-- Every edge of the disks is that of a morphism of families of unions of planes. -/
theorem exists_planeFam_hom (e : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋1⦌) :
    ∃ (X Y : PlaneFam.{w}) (F : X.1 ⟶ Y.1)
      (hF : edge F ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌)), e = ⟨edge F, hF⟩ := by
  obtain ⟨ε, hε⟩ := e
  obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq ε
  exact ⟨⟨X, mem_diskSimplex ⟨edge F, hε⟩ ⟨⟨0⟩⟩⟩, ⟨Y, mem_diskSimplex ⟨edge F, hε⟩ ⟨⟨1⟩⟩⟩, F,
    hε, rfl⟩

theorem comodDisk_proj :
    comodDisk k H ≫ PrOp.proj k =
      (Disk2Op.{w + 1} false false).ι ≫ (Mfld2Op.{w + 1} false).2 := by
  refine nerve_hom_ext_edges fun e => ?_
  obtain ⟨X, Y, F, hF, rfl⟩ := exists_planeFam_hom e
  refine ((congrArg _ (comodDisk_edge k H F hF)).trans (PrOp.proj_app_edge _)).trans
    (Eq.trans ?_ (proj_app_edge F).symm)
  refine mk₁_finPtd_eq _ _ ((card_stdValue k H _).trans (card_tagOf X))
    ((card_stdValue k H _).trans (card_tagOf Y)) fun i => ?_
  refine (index_stdStrict k H (tagMap F) i).trans ?_
  rw [index_tagMap, Option.map_map]
  rfl

/-- The map is an algebra over the disks. -/
theorem isDiskAlgebra_comodDisk :
    IsDiskAlgebra false false (PrOp.proj k) (comodDisk k H) := by
  refine ⟨isSymmetricMonoidal_proj k, comodDisk_proj k H, fun e he => ?_⟩
  obtain ⟨X, Y, F, hF, rfl⟩ := exists_planeFam_hom e
  rw [comodDisk_edge k H F hF]
  exact (isUniversalHom_stdStrict k H (tagMap F)
    (isFibreBijective_tagMap F hF he)).isCoCartesianEdge

/-- **The comodules are a disk algebra**: comodules over a commutative Hopf algebra over a field,
with the symmetry and the trivial twist, are the value on the plane of an algebra over the
oriented disks. -/
theorem exists_isDiskAlgebraOf_comod [IsLocallyPresentable.{w} (Comod.{w, w, w} k H)] :
    ∃ 𝔸, IsDiskAlgebra false false (PrOp.proj k) 𝔸 ∧
      IsDiskAlgebraOf 𝔸 ⟨Comod.{w, w, w} k H⟩ (Iso.refl _) :=
  ⟨comodDisk k H, isDiskAlgebra_comodDisk k H, isDiskAlgebra_comodDisk k H,
    isBalancedBraidedImage_comodDisk k H⟩

end FactorizationHomology.Bridge

end

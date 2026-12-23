/-
Coherent functors on surfaces from coherent data on all families of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.SingleTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceValues
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# Coherent data on all families, on one-member families

Coherent data on all families of surfaces give coherent functors on surfaces through the
one-member families, and their map on the simplices over the one-point set is that of these
functors.

* `FamPseudoOn.singlesFunctor`, `FamPseudoOn.singlesData`: the functor and the coherent functors.
* `FamPseudoOn.classTri_singlesData`: their triangles.
* `FamPseudoOn.ι_toMap_eq_singlesData`: the maps agree over the one-point set.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve DiskFunctor DiskFunctor.LinearStructure

/-- The one-member families, functorially, in the class of all morphisms. -/
def wideSingleFunctor : Surface.{w + 1} false ⥤ surfClass.{w}.Wide where
  obj := singleFam
  map := wideSingle
  map_id M := FamClass.wide_ext (singleHom_id M)
  map_comp := wideSingle_comp

/-- A morphism of one-member families that keeps the member is that of its component. -/
theorem singleHom_component {M N : Surface.{w + 1} false} (F : surfSingle M ⟶ surfSingle N)
    (hF : IsKept F) : Mfld2Op.singleHom (component rfl rfl F hF) = F := by
  have h : Fam.Hom.index F (0 : Fin 1) = some (0 : Fin 1) := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hF (0 : Fin 1))
    exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))
  rw [eq_component rfl rfl F hF (f := slot F h) (slot_spec F h)]
  refine hom_ext_slots (funext fun i => ?_) fun i j hG hH => ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (index_singleHom _ 0).trans h.symm
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact slot_singleHom _ hG

theorem exists_eq_surfSingle {X : SurfFam.{w}} (hX : X.1 = 1) : ∃ M, X = surfSingle M := by
  obtain ⟨n, m⟩ := X
  change n = 1 at hX
  subst hX
  exact ⟨m 0, congrArg (Sigma.mk 1) (funext fun i => congrArg m (Subsingleton.elim i 0))⟩

namespace FamPseudoOn

variable {k : Type w} [CommRing k] (W : FamPseudoOn k surfClass.{w} fun _ => True)

/-- A surface as a one-member family with the trivial property. -/
abbrev singleIn (M : Surface.{w + 1} false) : surfClass.{w}.In fun _ => True :=
  ⟨singleFam M, fun _ => trivial⟩

/-- The functor on surfaces of the data at one-member families. -/
def singlesFunctor : DiskFunctor.{w, w + 1} (Surface.continuous_comp.{w + 1} false)
    fun _ : Surface.{w + 1} false => True :=
  (W.diskFunctor.comap wideSingleFunctor (fun _ _ => continuous_wideSingle)
    (fun _ _ _ => trivial)).conj (fun M => Cat.of (W.value M.1 trivial).carrier)
      (fun M => oneIncl (rfl : PrOp.Fam.single (W.value M.1 trivial) = _))
      (fun M => oneEval (rfl : PrOp.Fam.single (W.value M.1 trivial) = _))
      (fun _ => oneIncl_comp_oneEval rfl) (fun _ => oneEval_comp_oneIncl rfl)

theorem index_val_single {M N : Surface.{w + 1} false} (f : M ⟶ N) (i : Fin 1) :
    PrOp.Fam.Hom.index ((W.val (singleIn M) (singleIn N)).obj ⟨wideSingle f⟩) i ≠ none :=
  fun h => FamPseudo.index_wideSingle_ne_none f i
    ((congrFun (W.index_val (X := singleIn M) (Y := singleIn N) (wideSingle f)) i).symm.trans h)

/-- Its linear structure. -/
def singlesStructure : W.singlesFunctor.LinearStructure k where
  preadditive M := (W.value M.1 trivial).preadditive
  linear M := (W.value M.1 trivial).linear
  isLocallyPresentable M := (W.value M.1 trivial).isLocallyPresentable
  map_additive {M N} a := (additive_linear_preservesColimits_oneMap rfl rfl _
    (W.index_val_single (M := M.1) (N := N.1) a)).1
  map_linear {M N} a := (additive_linear_preservesColimits_oneMap rfl rfl _
    (W.index_val_single (M := M.1) (N := N.1) a)).2.1
  map_preservesColimits {M N} a := (additive_linear_preservesColimits_oneMap rfl rfl _
    (W.index_val_single (M := M.1) (N := N.1) a)).2.2

theorem isStrictId_singlesFunctor : W.singlesFunctor.IsStrictId :=
  IsStrictId.conj _ _ _ _ _ _ (IsStrictId.comap _ _ _ _ W.isStrictId_diskFunctor)

/-- The coherent functors on surfaces. -/
def singlesData : LinearData k (Surface.{w + 1} false) (Surface.continuous_comp.{w + 1} false) :=
  linearData (L := W.singlesStructure) (Large := fun _ => False) (fun _ h => h)
    fun M => DiskFunctor.LinearStructure.Pick.taut ⟨M, trivial⟩ id

/-- The triangle of the data at one-member families. -/
abbrev singlesTri {M N O : Surface.{w + 1} false} {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) : Tri k :=
  ⟨_, _, _, (W.val (singleIn M) (singleIn N)).obj ⟨wideSingle f⟩,
    (W.val (singleIn N) (singleIn O)).obj ⟨wideSingle g⟩,
    (W.val (singleIn M) (singleIn O)).obj ⟨wideSingle h⟩, W.triangleCell (singleClass c)⟩

/-- The triangles of the coherent functors are those of the data at one-member families. -/
theorem classTri_singlesData {M N O : Surface.{w + 1} false} {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    W.singlesData.classTri c = W.singlesTri c := by
  refine ((tri_linearData_out (L := W.singlesStructure) (Large := fun _ => False) (fun _ h => h)
    (fun M => DiskFunctor.LinearStructure.Pick.taut ⟨M, trivial⟩ id) (D := ⟨M, trivial⟩)
    (D' := ⟨N, trivial⟩) id id
    W.isStrictId_singlesFunctor rfl rfl c)).trans (Eq.symm ?_)
  refine (tri_eq_membTri (A := W.value M trivial) (B := W.value N trivial) (D := W.value O trivial)
    rfl rfl rfl (W.index_val_single f) (W.index_val_single g) (W.index_val_single h)
    (W.triangleCell (singleClass c))).trans ?_
  induction c using Quotient.ind with | _ γ =>
  refine tri_compCell_eq _ _ _ _ _ _ _ _ rfl rfl rfl (NatTrans.ext (funext fun x => ?_))
  refine (membTri_app (A := W.value M trivial) (B := W.value N trivial) (D := W.value O trivial)
    rfl rfl rfl rfl (W.triangleCell (X := singleIn M) (Y := singleIn N) (Z := singleIn O)
      (singleClass (Path.Homotopic.Quotient.mk γ))) x).trans
      (Eq.trans ?_ (FamPseudo.valuesTri_single.sandwich_app _ _ _ _).symm)
  let x₀ := (oneIncl (rfl : PrOp.Fam.single (W.value M trivial) = _)).obj x
  have hc : W.triangleCell (X := singleIn M) (Y := singleIn N) (Z := singleIn O)
      (singleClass (Path.Homotopic.Quotient.mk γ)) =
      ((W.val (singleIn M) (singleIn O)).map (X := ⟨wideSingle h⟩) (Y := ⟨wideSingle (f ≫ g)⟩)
        (Path.Homotopic.Quotient.mk (γ.map continuous_wideSingle)) ≫
          eqToHom (W.val_congr (wideSingle_comp f g))) ≫ W.comp (X := singleIn M) (Y := singleIn N)
            (Z := singleIn O) (wideSingle f) (wideSingle g) := by
    refine congrArg (· ≫ _) ?_
    exact (W.val_map_cast _ rfl (wideSingle_comp f g).symm).trans (Category.id_comp _)
  refine paste (oneEval (rfl : PrOp.Fam.single (W.value O trivial) = _))
    ((congrArg (cellApp · x₀) hc).trans ((cellApp_comp _ _ x₀).trans
      (congrArg (· ≫ _) (cellApp_comp _ _ x₀)))) (cellApp_eqToHom _ x₀)
    (eqToHom_app (congrArg PrOp.Fam.Hom.functor
      (W.val_congr (X := singleIn M) (Y := singleIn O) (wideSingle_comp f g))) x₀) ?_
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_app
    (membTriComp_eq (A := W.value M trivial) (B := W.value N trivial) (D := W.value O trivial)
      rfl rfl rfl ((W.val (singleIn M) (singleIn N)).obj ⟨wideSingle f⟩)
      ((W.val (singleIn N) (singleIn O)).obj ⟨wideSingle g⟩)) x))
where
  paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (Φ : A ⥤ B) {a b b' c : A} {d : B}
      {u : a ⟶ c} {m : a ⟶ b} {e : b ⟶ b'} {n : b' ⟶ c} {e' : b ⟶ b'} {p : b = b'}
      {s : Φ.obj c = d} {P : Φ.obj a = Φ.obj a} {R : d = d} {t : Φ.obj a ⟶ d}
      (hu : u = (m ≫ e) ≫ n) (he : e = eqToHom p) (he' : e' = eqToHom p)
      (ht : t = Φ.map m ≫ Φ.map (e' ≫ n) ≫ eqToHom s) :
      Φ.map u ≫ eqToHom s = eqToHom P ≫ t ≫ eqToHom R := by
    subst hu he he' ht
    simp

/-- The triangle of the data at families with one member is that at the members. -/
theorem tri_component {X Y Z : SurfFam.{w}} (hX : X.1 = 1) (hY : Y.1 = 1) (hZ : Z.1 = 1)
    {F : X ⟶ Y} {G : Y ⟶ Z} {H : X ⟶ Z} (hF : IsKept F) (hG : IsKept G) (hH : IsKept H)
    (c : Path.Homotopic.Quotient H (F ≫ G)) :
    (⟨_, _, _,
        (W.val ⟨⟨X⟩, fun _ => trivial⟩ ⟨⟨Y⟩, fun _ => trivial⟩).obj ⟨FamPseudo.wideHom F⟩,
        (W.val ⟨⟨Y⟩, fun _ => trivial⟩ ⟨⟨Z⟩, fun _ => trivial⟩).obj ⟨FamPseudo.wideHom G⟩,
        (W.val ⟨⟨X⟩, fun _ => trivial⟩ ⟨⟨Z⟩, fun _ => trivial⟩).obj ⟨FamPseudo.wideHom H⟩,
        W.triangleCell (X := ⟨⟨X⟩, fun _ => trivial⟩) (Y := ⟨⟨Y⟩, fun _ => trivial⟩)
          (Z := ⟨⟨Z⟩, fun _ => trivial⟩) (FamClass.liftClass (F := FamPseudo.wideHom H)
            (G := FamPseudo.wideHom F ≫ FamPseudo.wideHom G) c)⟩ : Tri k) =
      W.singlesTri ((componentClass hX hZ hH (isKept_comp hF hG) c).cast rfl
        (component_comp hX hY hZ F G hF hG).symm) := by
  obtain ⟨M, rfl⟩ := exists_eq_surfSingle hX
  obtain ⟨N, rfl⟩ := exists_eq_surfSingle hY
  obtain ⟨O, rfl⟩ := exists_eq_surfSingle hZ
  induction c using Quotient.ind with | _ γ =>
  refine W.tri_congr (X := singleIn M) (Y := singleIn N) (Z := singleIn O)
    (FamClass.wide_ext (singleHom_component F hF).symm)
    (FamClass.wide_ext (singleHom_component G hG).symm)
    (FamClass.wide_ext (singleHom_component H hH).symm) ?_
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t =>
    FamClass.wide_ext (singleHom_component (γ t) (isKept_path hH γ t)).symm)

/-- On the simplices over the one-point set the map of the data is that of the coherent
functors. -/
theorem ι_toMap_eq_singlesData :
    (underlying (Mfld2Op.{w + 1} false).2).ι ≫
        W.toMap (𝟙 (Mfld2Op.{w + 1} false).1) (fun _ _ => trivial) (fun _ => trivial) =
      W.singlesData.toPrOp (Surface.forget.{w + 1} false) := by
  refine Eq.trans (LinearData.comp_toPrOp_eq W.singlesData (𝟙 _) _ fun σ => ?_).symm
    (Category.id_comp _)
  let hS := isUnarySimplex_simplexFunctor (U := Surface.forget.{w + 1} false)
    (hC := Surface.continuous_comp.{w + 1} false) σ
  let h₀₁ : ULift.up.{w + 1} (0 : Fin 3) ≤ ULift.up 1 := show (0 : Fin 3) ≤ 1 by decide
  let h₁₂ : ULift.up.{w + 1} (1 : Fin 3) ≤ ULift.up 2 := show (1 : Fin 3) ≤ 2 by decide
  have hc : hS.triangleClass h₀₁ h₁₂ =
      (componentClass (hS.card _) (hS.card _) (hS.isKept _)
        (isKept_comp (hS.isKept _) (hS.isKept _))
        (FamPseudo.triangleClass (simplexFunctor σ) h₀₁ h₁₂)).cast rfl
          (component_comp (hS.card _) (hS.card _) (hS.card _) _ _ (hS.isKept _)
            (hS.isKept _)).symm := by
    refine Eq.symm ((congrArg (fun c => Path.Homotopic.Quotient.cast c rfl _)
      (componentClass_cast (hS.card _) (hS.card _) (hS.isKept _) (hS.isKept _) (hS.isKept _)
        (isKept_comp (hS.isKept _) (hS.isKept _)) rfl (pointHom_comp _ _ _).symm _)).trans
          (Path.Homotopic.Quotient.cast_cast _ _ _ _ _))
  refine (W.classTri_singlesData (hS.triangleClass h₀₁ h₁₂)).trans
    ((congrArg (fun c => W.singlesTri c) hc).trans ?_)
  refine (W.tri_component (hS.card _) (hS.card _) (hS.card _) (hS.isKept _) (hS.isKept _)
    (hS.isKept _) (FamPseudo.triangleClass (simplexFunctor σ) h₀₁ h₁₂)).symm.trans ?_
  exact congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 3)) => D.tri h₀₁ h₁₂)
    (OrderData.ofFunctor_toFunctor (k := k) (W.simplexData (𝟙 (Mfld2Op.{w + 1} false).1)
      (fun _ _ => trivial) (fun _ => trivial)
      ((underlying (Mfld2Op.{w + 1} false).2).ι.app (op ⦋2⦌) σ))).symm

end FamPseudoOn

end FactorizationHomology.Bridge

end

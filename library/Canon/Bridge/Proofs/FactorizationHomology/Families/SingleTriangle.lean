/-
The triangles of values at families, read at one-member families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FamilyUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Determined

/-!
# Triangles at one-member families

* `singleFam M`, `singleClass`: one-member families in the class of all morphisms and the classes
  of their paths.
* `FamPseudo.valueCocone q`: the cocone at a surface of a value at its one-member family.
* `FamPseudo.valuesTri_single`: the triangle of values out of two unions of planes is that of
  this cocone.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve DiskFunctor DiskFunctor.LinearStructure

/-- The one-member family of a surface, in the class of all morphisms. -/
abbrev singleFam (M : Surface.{w + 1} false) : surfClass.{w}.Wide :=
  ⟨surfSingle M⟩

/-- The one-member family of a union of planes, in the class of all morphisms. -/
abbrev singleDisk (K : DiskSurf.{w}) : surfClass.{w}.In (Surface.IsDiskUnion false) :=
  ⟨singleFam K.1, fun _ => K.2⟩

/-- The morphism of one-member families of a morphism, in the class of all. -/
abbrev wideSingle {M N : Surface.{w + 1} false} (f : M ⟶ N) : singleFam M ⟶ singleFam N :=
  FamPseudo.wideHom (Mfld2Op.singleHom f)

theorem continuous_wideSingle {M N : Surface.{w + 1} false} :
    Continuous fun f : M ⟶ N => wideSingle f :=
  continuous_induced_rng.2 continuous_singleHom

theorem wideSingle_comp {M N O : Surface.{w + 1} false} (f : M ⟶ N) (g : N ⟶ O) :
    wideSingle (f ≫ g) = wideSingle f ≫ wideSingle g :=
  FamClass.wide_ext (singleHom_comp f g)

/-- The class of the paths of one-member families of a class of paths. -/
def singleClass {M N O : Surface.{w + 1} false} {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    Path.Homotopic.Quotient (wideSingle h) (wideSingle f ≫ wideSingle g) :=
  (c.map ⟨_, continuous_wideSingle⟩).cast rfl (wideSingle_comp f g).symm

/-- A triangle of families that have one member is that of its members. -/
theorem tri_eq_membTri {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}
    {A B D : Pr.{w, w, w + 1} k} (eX : X = PrOp.Fam.single A) (eY : Y = PrOp.Fam.single B)
    (eZ : Z = PrOp.Fam.single D) {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hf : ∀ i, PrOp.Fam.Hom.index f i ≠ none) (hg : ∀ i, PrOp.Fam.Hom.index g i ≠ none)
    (hh : ∀ i, PrOp.Fam.Hom.index h i ≠ none) (a : h ⟶ f ≫ g) :
    (⟨X, Y, Z, f, g, h, a⟩ : Tri k) =
      ⟨PrOp.Fam.single A, PrOp.Fam.single B, PrOp.Fam.single D,
        PrOp.Fam.Hom.ofFunctor (memb eX eY f) (additive_linear_preservesColimits_oneMap eX eY f hf),
        PrOp.Fam.Hom.ofFunctor (memb eY eZ g) (additive_linear_preservesColimits_oneMap eY eZ g hg),
        PrOp.Fam.Hom.ofFunctor (memb eX eZ h) (additive_linear_preservesColimits_oneMap eX eZ h hh),
        compCell (additive_linear_preservesColimits_oneMap eX eZ h hh)
          (additive_linear_preservesColimits_oneMap eX eY f hf)
          (additive_linear_preservesColimits_oneMap eY eZ g hg)
          (membTri eX eY eZ rfl a)⟩ :=
  tri_eq_compCell eX eY eZ f g h hf hg hh a _ _ _ (membTri eX eY eZ rfl a)
    (fun x => Functor.congr_obj (membTriComp_eq eX eY eZ f g) x) fun x =>
      membTri_app eX eY eZ rfl a x

namespace DiskFunctor.PathCocone

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor hC P} {M : C} {E : Type*} [Category E]

/-- A move to an equal end followed by the comparison there. -/
theorem move_cast_cell (G : F.PathCocone M E) {X D : {D : C // P D}} {h g₁ g₂ : X.1 ⟶ M}
    (γ : Path h g₁) (e : g₂ = g₁) {a : X.1 ⟶ D.1} {b : D.1 ⟶ M} (w₁ : a ≫ b = g₁)
    (w₂ : a ≫ b = g₂) :
    G.action.move X (γ.cast rfl e) ≫ (G.cocone.cell a b g₂ w₂).hom =
      G.action.move X γ ≫ (G.cocone.cell a b g₁ w₁).hom := by
  subst e
  rfl

end DiskFunctor.PathCocone

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} {N : Surface.{w + 1} false}
  {E : Pr.{w, w, w + 1} k}
  (q : V.toOn.Pick IsLargeSurface.{w + 1, w} (singleFam N) fun _ => E)

/-- The cocone at a surface of a value at its one-member family. -/
abbrev valueCocone : V.surfaceFunctor.PathCocone N E.carrier :=
  singleRestrict ((V.famCocone' q.col).postcomp
    (oneEval (rfl : PrOp.Fam.single E = PrOp.Fam.single E)))

theorem isUnaryHom_step {K : DiskSurf.{w}}
    (j : FamPseudoOn.PickIndex V.toOn IsLargeSurface.{w + 1, w})
    (f : singleFam K.1 ⟶ j.1) (hj : ∀ i, OperadicNerve.Fam.Hom.index f.1 i ≠ none) :
    ∀ i, PrOp.Fam.Hom.index (FamPseudoOn.step (fun {_ _} => isLargeSurface_of_hom)
      (i := FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K)
        fun _ => not_isLargeSurface_of_isDiskUnion K.2) (j := j) f).hom i ≠ none := by
  intro i
  rw [FamPseudoOn.Factor.index_hom]
  exact hj i

theorem index_wideSingle_ne_none {M M' : Surface.{w + 1} false} (f : M ⟶ M') (i : Fin 1) :
    OperadicNerve.Fam.Hom.index (wideSingle f).1 i ≠ none :=
  fun h => Option.some_ne_none _ ((index_singleHom f i).symm.trans h)

/-- The triangle of values out of two unions of planes to a value at a one-member family is the
triangle of the cocone at the surface. -/
theorem valuesTri_single (hN : ¬ IsLargeSurface.{w + 1, w} N)
    (hG : V.surfaceStructure.IsUniversal (D := asPresentable E) (valueCocone q))
    {K K' : DiskSurf.{w}} {f : K.1 ⟶ K'.1} {g : K'.1 ⟶ N} {h : K.1 ⟶ N}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    FamPseudoOn.valuesTri (fun {_ _} => isLargeSurface_of_hom)
        (FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K)
          fun _ => not_isLargeSurface_of_isDiskUnion K.2)
        (FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K')
          fun _ => not_isLargeSurface_of_isDiskUnion K'.2)
        ⟨singleFam N, _, q⟩ (singleClass c) =
      sideTriangle (D := K) (D' := K')
        (Pick.ofUniversal (L := V.surfaceStructure) hN (D := asPresentable E) (valueCocone q) hG)
        c := by
  induction c using Quotient.ind with | _ γ =>
  let hD : ∀ K : DiskSurf.{w}, ∀ _ : Fin 1, ¬ IsLargeSurface.{w + 1, w} K.1 :=
    fun K _ => not_isLargeSurface_of_isDiskUnion K.2
  let j : FamPseudoOn.PickIndex V.toOn IsLargeSurface.{w + 1, w} := ⟨singleFam N, _, q⟩
  let eE : PrOp.Fam.single E = PrOp.Fam.single E := rfl
  have eh := FamPseudoOn.fn_out (V := V.toOn) (fun {_ _} => isLargeSurface_of_hom)
    (D := singleDisk K) (hD K) j (wideSingle h)
  have eg := FamPseudoOn.fn_out (V := V.toOn) (fun {_ _} => isLargeSurface_of_hom)
    (D := singleDisk K') (hD K') j (wideSingle g)
  have ef := FamPseudoOn.fn_out (V := V.toOn) (fun {_ _} => isLargeSurface_of_hom)
    (D := singleDisk K) (hD K)
    (FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K') (hD K')) (wideSingle f)
  let T := FamPseudoOn.valuesTri (fun {_ _} => isLargeSurface_of_hom)
    (FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K) (hD K))
    (FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K') (hD K')) j
    (singleClass (Path.Homotopic.Quotient.mk γ))
  refine Eq.trans (tri_eq_membTri (A := V.value K.1 K.2) (B := V.value K'.1 K'.2) (D := E)
    rfl rfl rfl
    (isUnaryHom_step (V := V) (FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K') (hD K'))
      _ (index_wideSingle_ne_none f))
    (isUnaryHom_step (V := V) j _ (index_wideSingle_ne_none g))
    (isUnaryHom_step (V := V) j _ (index_wideSingle_ne_none h)) T.cell) ?_
  refine tri_compCell_eq _ _ _ _ _ _ _ _
    (congrArg (fun Φ => (oneIncl (rfl : PrOp.Fam.single (V.value K.1 K.2) = _) ⋙ Φ) ⋙
      oneEval eE) eh)
    (congrArg (fun Φ => (oneIncl (rfl : PrOp.Fam.single (V.value K.1 K.2) = _) ⋙ Φ) ⋙
      oneEval (rfl : PrOp.Fam.single (V.value K'.1 K'.2) = _)) ef)
    (congrArg (fun Φ => (oneIncl (rfl : PrOp.Fam.single (V.value K'.1 K'.2) = _) ⋙ Φ) ⋙
      oneEval eE) eg) (NatTrans.ext (funext fun x => ?_))
  let x₀ : (V.obj (diskSingle K)).total := (V.diag K).obj x
  let γ' : Path (wideSingle h) (wideSingle f ≫ wideSingle g) :=
    (γ.map continuous_wideSingle).cast rfl (wideSingle_comp f g).symm
  have h₁ := NatTrans.congr_app (FamPseudoOn.pathMap_out (V := V.toOn)
    (fun {_ _} => isLargeSurface_of_hom) (D := singleDisk K) (hD K) j γ') x₀
  have h₂ := NatTrans.congr_app (FamPseudoOn.mapComp_out (V := V.toOn)
    (fun {_ _} => isLargeSurface_of_hom) (D := singleDisk K) (D' := singleDisk K') (hD K) (hD K')
    j (wideSingle f) (wideSingle g) (wideSingle f ≫ wideSingle g) rfl) x₀
  have h₃ := NatTrans.congr_app (q.col.move_cast_cell (X := singleDisk K) (D := singleDisk K')
    (γ.map continuous_wideSingle) (wideSingle_comp f g).symm (a := wideSingle f)
    (b := wideSingle g) (wideSingle_comp f g).symm rfl) x₀
  have hp : FamPseudo.widePath (γ.map continuous_singleHom) = γ.map continuous_wideSingle :=
    Path.ext rfl
  refine (membTri_app (A := V.value K.1 K.2) (B := V.value K'.1 K'.2) (D := E) rfl rfl rfl rfl
    T.cell x).trans (Eq.trans ?_ (sandwich_app _ _ _ _).symm)
  exact paste (oneEval eE)
    (congrArg₂ (· ≫ ·) (h₁.trans (sandwich_app _ _ _ _)) (h₂.trans (sandwich_app _ _ _ _))) h₃
    (congrArg (fun p => (q.col.action.move (singleDisk K) p).app x₀) hp)
    (s' := congrArg (fun y => (oneEval eE).obj
      ((q.col.cocone.leg (singleDisk K') (wideSingle g)).obj y)) (V.eval_diag_obj K' _).symm)
where
  sandwich_app {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {F F' G' G : A ⥤ B}
      (p : F = F') (m : F' ⟶ G') (r : G' = G) (x : A) :
      (eqToHom p ≫ m ≫ eqToHom r).app x = eqToHom (congrArg (fun T => T.obj x) p) ≫ m.app x ≫
        eqToHom (congrArg (fun T => T.obj x) r) := by
    subst p r
    simp
  paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (Φ : A ⥤ B) {a₀ a₁ b₀ b₁ c₀ c₁ d : A}
      {d' d'' : B} {u : a₀ ⟶ c₁} {p : a₀ = a₁} {m' : a₁ ⟶ b₁} {r : b₁ = b₀} {r' : b₀ = b₁}
      {cl : b₁ ⟶ d} {t : d = c₁} {m : a₁ ⟶ c₀} {cl' : c₀ ⟶ d} {mw : a₁ ⟶ c₀}
      {s : Φ.obj c₁ = d'} {s' : Φ.obj d = d''} {P : Φ.obj a₀ = Φ.obj a₁}
      {R : d'' = d'}
      (hu : u = (eqToHom p ≫ m' ≫ eqToHom r) ≫ eqToHom r' ≫ cl ≫ eqToHom t)
      (hm : m' ≫ cl = m ≫ cl') (hw : mw = m) :
      Φ.map u ≫ eqToHom s =
        eqToHom P ≫ (Φ.map mw ≫ (Φ.map cl' ≫ 𝟙 _) ≫ eqToHom s') ≫ eqToHom R := by
    subst hu hw p t r s' R
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rw [← Φ.map_comp, hm]

end FamPseudo

end FactorizationHomology.Bridge

end

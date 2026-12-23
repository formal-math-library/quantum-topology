/-
The companion system of the oriented bordism bicategory.
-/
import Canon.Lemmas.Bordism.Oriented.CompanionCell
import Canon.Lemmas.Bicategory.Companions.Basic

/-!
# The companion system of the bordism bicategory

The tight morphisms between closed manifolds are the diffeomorphisms, and their companions are
the cylinders with one end read through them.  A core of a square between two bordisms is a map
of the underlying manifolds; it lies over diffeomorphisms of the ends when it is a diffeomorphism
which carries the collars along them, and then the square gives the class of a mapping cylinder.

## Main definitions

* `BordismB.mapGlue p q`: the map of gluings given by maps of the two pieces.
* `Oriented.CobBicat.companions m`: the companion system of `CobBicat m`.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' P' : ClosedOrientedManifold m} {S : BordismB M N} {T : BordismB N P}
  {S' : BordismB M' N'} {T' : BordismB N' P'}

open Classical in
/-- The map of gluings which is `p` on the first piece and `q` on the rest of the second. -/
def mapGlue (p : S.carrier → S'.carrier) (q : T.carrier → T'.carrier) (x : (glue S T).carrier) :
    (glue S' T').carrier :=
  if h : ∃ w, glueL S T w = x then glueL S' T' (p h.choose)
  else glueR S' T' (q ((glue_cases S T x).resolve_left
    (fun ⟨w, hw⟩ => h ⟨w, hw.symm⟩)).choose)

/-- A map which is `p` and `q` on the two pieces is `mapGlue p q`. -/
theorem mapGlue_eq {p : S.carrier → S'.carrier} {q : T.carrier → T'.carrier}
    {e : (glue S T).carrier → (glue S' T').carrier}
    (hL : ∀ w, e (glueL S T w) = glueL S' T' (p w))
    (hR : ∀ w, e (glueR S T w) = glueR S' T' (q w)) : mapGlue p q = e := by
  funext x
  unfold mapGlue
  split_ifs with h
  · exact (hL _).symm.trans (congrArg e h.choose_spec)
  · have h' := ((glue_cases S T x).resolve_left (fun ⟨w, hw⟩ => h ⟨w, hw.symm⟩)).choose_spec
    exact (hR _).symm.trans (congrArg e h'.symm)

end BordismB

namespace Oriented

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' X'' Y Y' Y'' Z Z' : CobBicat m}

/-- An isomorphism of relabelled bordisms lies over the two diffeomorphisms. -/
theorem isCellMap_collarDiffeo {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    (e : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ))
    {p : BordismB.carrier f → BordismB.carrier g} (h : ∀ x, e x = p x) : IsCellMap φ ψ p := by
  obtain ⟨ε, hε, hi⟩ := e.inCollar
  obtain ⟨ε', hε', ho⟩ := e.outCollar
  refine ⟨e.toDiffeomorph, h, e.preserves, min ε ε', lt_min hε hε',
    fun q hq => hi q (lt_of_lt_of_le hq (min_le_left _ _)), fun q hq => ?_⟩
  refine Eq.trans ?_ (ho (q.1, ψ.1 q.2) (lt_of_lt_of_le hq (min_le_right _ _)))
  exact congrArg (fun y => e.toDiffeomorph (f.outCollar (q.1, y))) (ψ.symm_apply_apply q.2).symm

/-- The cell of a map over two diffeomorphisms is that of any isomorphism with its values. -/
theorem cell_squareDiffeo {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {p : BordismB.carrier f → BordismB.carrier g} (h : IsCellMap φ ψ p)
    (e : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ))
    (he : ∀ x, e x = p x) : cell φ ψ (squareDiffeo h) = cell φ ψ e :=
  congrArg (cell φ ψ) (CollarDiffeo.ext fun x => (squareDiffeo_apply h x).trans (he x).symm)

theorem isCellMap_id (f : X ⟶ Y) :
    IsCellMap (Tight.refl X) (Tight.refl Y) (id : BordismB.carrier f → BordismB.carrier f) :=
  isCellMap_collarDiffeo (φ := Tight.refl X) (ψ := Tight.refl Y) (f := f) (g := f)
    (CollarDiffeo.refl f) fun _ => rfl

theorem isCellMap_comp {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''} {φ : Tight X X'}
    {ψ : Tight Y Y'} {φ' : Tight X' X''} {ψ' : Tight Y' Y''}
    {p : BordismB.carrier f → BordismB.carrier g} {q : BordismB.carrier g → BordismB.carrier h}
    (hp : IsCellMap φ ψ p) (hq : IsCellMap φ' ψ' q) :
    IsCellMap (φ.trans φ') (ψ.trans ψ') (q ∘ p) :=
  isCellMap_collarDiffeo (φ := φ.trans φ') (ψ := ψ.trans ψ') (f := f) (g := h)
    (((squareDiffeo hp).relabelOut ψ').trans ((squareDiffeo hq).relabelIn φ)) fun x =>
        (squareDiffeo_apply hq _).trans (congrArg q (squareDiffeo_apply hp x))

theorem glueSquare_glueL {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn f' φ))
    (q : CollarDiffeo (BordismB.readOut g χ) (BordismB.readIn g' ψ))
    (w : BordismB.carrier f) : glueSquare p q (glueL f g w) = glueL f' g' (p w) := by
  have e : (slideDiffeo ψ f g').symm (glueL f (BordismB.readIn g' ψ) w) =
      glueL (BordismB.readOut f ψ) g' w :=
    ((slideDiffeo ψ f g').toDiffeomorph.symm_apply_eq).2 (slideDiffeo_glueL ψ f g' w).symm
  exact (congrArg _ (congrArg _ (glueDiffeo_glueL (CollarDiffeo.refl f) q w))).trans
    ((congrArg _ e).trans (glueDiffeo_glueL p (CollarDiffeo.refl g') w))

theorem glueSquare_glueR {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn f' φ))
    (q : CollarDiffeo (BordismB.readOut g χ) (BordismB.readIn g' ψ))
    (w : BordismB.carrier g) : glueSquare p q (glueR f g w) = glueR f' g' (q w) := by
  have e : (slideDiffeo ψ f g').symm (glueR f (BordismB.readIn g' ψ) (q w)) =
      glueR (BordismB.readOut f ψ) g' (q w) :=
    ((slideDiffeo ψ f g').toDiffeomorph.symm_apply_eq).2 (slideDiffeo_glueR ψ f g' (q w)).symm
  exact (congrArg _ (congrArg _ (glueDiffeo_glueR (CollarDiffeo.refl f) q w))).trans
    ((congrArg _ e).trans (glueDiffeo_glueR p (CollarDiffeo.refl g') (q w)))

theorem glueSquare_apply {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {p : BordismB.carrier f → BordismB.carrier f'} {q : BordismB.carrier g → BordismB.carrier g'}
    (hp : IsCellMap φ ψ p) (hq : IsCellMap ψ χ q) (x : BordismB.carrier (f ≫ g)) :
    glueSquare (squareDiffeo hp) (squareDiffeo hq) x = mapGlue p q x :=
  (congrFun (mapGlue_eq (e := glueSquare (squareDiffeo hp) (squareDiffeo hq))
    (fun w => (glueSquare_glueL _ _ w).trans (congrArg _ (squareDiffeo_apply hp w)))
    fun w => (glueSquare_glueR _ _ w).trans (congrArg _ (squareDiffeo_apply hq w))) x).symm

theorem isCellMap_mapGlue {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {p : BordismB.carrier f → BordismB.carrier f'} {q : BordismB.carrier g → BordismB.carrier g'}
    (hp : IsCellMap φ ψ p) (hq : IsCellMap ψ χ q) :
    IsCellMap (f := f ≫ g) (g := f' ≫ g') φ χ (mapGlue p q) :=
  isCellMap_collarDiffeo (glueSquare (squareDiffeo hp) (squareDiffeo hq)) (glueSquare_apply hp hq)

theorem isCellMap_cylinderCongr (φ : Tight X X') :
    IsCellMap (f := 𝟙 X) (g := 𝟙 X') φ φ (cylinderCongrDiffeomorph φ.1) :=
  ⟨_, fun _ => rfl, preserves_cylinderCongrDiffeomorph φ, 1, one_pos, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- **The companion system of the bordism bicategory**: diffeomorphisms of closed manifolds, the
cylinders read through them, and the mapping cylinders of the diffeomorphisms of bordisms over
them. -/
def companions (m : ℕ) : Companions.{0, 0} (CobBicat m) where
  Tight := Tight
  refl := Tight.refl
  trans φ ψ := φ.trans ψ
  refl_trans _ := ClosedOrientedManifold.OrientedDiffeo.ext fun _ => rfl
  trans_refl _ := ClosedOrientedManifold.OrientedDiffeo.ext fun _ => rfl
  trans_assoc _ _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun _ => rfl
  companion := companion
  unitIso a := Iso.refl (𝟙 a)
  compIso := companionComp
  compIso_assoc φ ψ χ := by
    refine ((congrArg (fun t => _ ≫ t) (Category.comp_id _)).trans
      (companionComp_assoc φ ψ χ)).symm
  unitIso_left φ := ((congrArg₂ (fun a b => a ≫ b) (id_whiskerRight _ _)
    ((Category.comp_id _).trans (companionComp_refl_left φ))).trans (Category.id_comp _)).symm
  unitIso_right φ := ((congrArg₂ (fun a b => a ≫ b) (whiskerLeft_id _ _)
    ((Category.comp_id _).trans (companionComp_refl_right φ))).trans (Category.id_comp _)).symm
  Core f g := BordismB.carrier f → BordismB.carrier g
  IsOver φ ψ p := IsCellMap φ ψ p
  cell φ ψ _ h := cell φ ψ (squareDiffeo h)
  idCore f := id
  isOver_idCore := isCellMap_id
  cell_idCore f :=
    ((congrArg₂ (fun a b => a ≫ b) (whiskerLeft_id f (𝟙 _)) ((congrArg Iso.hom
      (cell_squareDiffeo (isCellMap_id f) (CollarDiffeo.refl f) fun _ => rfl)).trans
        (congrArg Iso.hom (cell_refl f)))).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans
        (congrArg (fun t => _ ≫ t) (id_whiskerRight (𝟙 _) f).symm))
  transCore p q := q ∘ p
  isOver_transCore := isCellMap_comp
  cell_transCore {a b a' b' a'' b''} {f g h} {φ ψ φ' ψ' p q} hp hq := by
    refine (congrArg (fun t => f ◁ (companionComp ψ ψ').hom ≫ t)
      (congrArg Iso.hom (cell_squareDiffeo (isCellMap_comp hp hq)
      (((squareDiffeo hp).relabelOut ψ').trans ((squareDiffeo hq).relabelIn φ))
      fun x => (squareDiffeo_apply hq _).trans (congrArg q (squareDiffeo_apply hp x))))).trans ?_
    refine (cell_trans (squareDiffeo hp) (squareDiffeo hq)).trans ?_
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
  glueCore p q := mapGlue p q
  isOver_glueCore := isCellMap_mapGlue
  cell_glueCore hp hq :=
    (congrArg Iso.hom (cell_squareDiffeo (isCellMap_mapGlue hp hq)
      (glueSquare (squareDiffeo hp) (squareDiffeo hq)) (glueSquare_apply hp hq))).trans
        (cell_glue _ _)
  unitCore _ _ φ := cylinderCongrDiffeomorph φ.1
  isOver_unitCore := isCellMap_cylinderCongr
  cell_unitCore {a a'} φ := by
    refine (congrArg Iso.hom (cell_squareDiffeo (isCellMap_cylinderCongr φ)
        (companionSquare (φ := φ) (χ' := Tight.refl a')
      (ρ := (Tight.refl a).trans φ) (ClosedOrientedManifold.OrientedDiffeo.ext fun _ => rfl))
          fun _ => rfl)).trans ?_
    refine (cell_companion (χ := Tight.refl a) (χ' := Tight.refl a') (φ := φ) (ψ := φ)
      (ClosedOrientedManifold.OrientedDiffeo.ext fun _ => rfl)).trans ?_
    exact congrArg₂ (fun a b => a ≫ b) (companionComp_refl_left φ)
      ((Category.id_comp _).trans
        (congrArg Iso.inv (Iso.ext (companionComp_refl_right φ))))

end CobBicat

end Oriented

end

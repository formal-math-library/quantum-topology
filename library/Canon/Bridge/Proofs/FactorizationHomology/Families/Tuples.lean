/-
The universal cocone at a family of small surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Interpret
import Canon.Bridge.Proofs.FactorizationHomology.Families.Product
import Canon.Lemmas.CategoryTheory.WhiskerLeftBijective

/-!
# The values at the members are universal at the family

* `FamPseudo.familyCocone m`: the cocone at a family whose coordinates are those at the members.
* `FamPseudo.readIso`: on tuples it is the product of the functors that read the members.
* `FamPseudo.exists_factor_family`, `FamPseudo.existsUnique_iso_family`: at a family of small
  surfaces it classifies the cocones with legs linear in every member.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve Surface Bicategory

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} {X : SurfFam.{w}}
  (m : ∀ l, V.Member (X.2 l))

/-- The values at the members. -/
abbrev valueFam : PrOp.Fam.{w} k :=
  PrOp.Fam.of fun l => (m l).value

/-- The cocone at a family whose coordinates are those at the members. -/
def familyCocone : V.diskFunctor.PathCocone X (valueFam m).total :=
  DiskFunctor.PathCocone.pi fun l => (m l).lift.precomp (inertHom X l)

theorem index_comp_inertHom {D : DiskFam.{w}} (f : D.1 ⟶ X) (l : Fin X.1) (i : Fin D.1.1) :
    Fam.Hom.index (f ≫ inertHom X l) i = some (0 : Fin 1) ↔ Fam.Hom.index f i = some l := by
  rw [Fam.Hom.index_comp, index_inertHom, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hjl : j = l
    · exact hjl ▸ hj
    · exact absurd ((if_neg hjl).symm.trans h).symm (Option.some_ne_none _)
  · exact fun h => ⟨l, h, if_pos rfl⟩

/-- A coordinate of a leg only sees the members sent to the member of the coordinate. -/
theorem isMultiOn_familyCocone (D : DiskFam.{w}) (f : D.1 ⟶ X) (l : Fin X.1) :
    IsMultiOn (fun i => Fam.Hom.index f i = some l)
      ((familyCocone m).cocone.leg D f ⋙ Pi.eval (fun l => (valueFam m).cat l) l) :=
  ((m l).isMultiOn D (f ≫ inertHom X l)).congr fun i => index_comp_inertHom f l i

variable [∀ l, Small.{w} (X.2 l)] (hV : V.HasProjections)

instance containsIdentities_invertedArrows {J : Type w} [SmallCategory J]
    (F : LocallyDiscrete J ⥤ᵖ Canon.PresentableLinearCategory.{w, w, w + 1} k) :
    (invertedArrows F).ContainsIdentities :=
  ⟨fun Y => by
    change IsIso (𝟙 Y : Y ⟶ Y).fiber
    rw [fibres_id_fiber]
    exact ((pushId F Y.base).app Y.fiber).isIso_hom⟩

/-- The tuples in the glued categories. -/
abbrev famQ : FamFibres X V ⥤ ∀ l, Glued (discDiagram V (X.2 l)) :=
  Functor.pi fun l => (invertedArrows (discDiagram V (X.2 l))).Q

theorem memberIncl_comp_inertHom (U : ∀ l, SmoothDiscs (smallCopy (X.2 l))) (l : Fin X.1) :
    inertHom ((famReps X).obj U).1 l ≫ Mfld2Op.singleHom ((discReps (X.2 l)).incl (U l)) =
      (famReps X).incl U ≫ inertHom X l :=
  (memberwise_comp_inertHom (X := X) (fun l => (discReps (X.2 l)).incl (U l)) l).symm

/-- A coordinate of a leg at unions of smooth discs, read at a member. -/
def readLeg (U : ∀ l, SmoothDiscs (smallCopy (X.2 l))) (l : Fin X.1) :
    (m l).lift.cocone.leg ((famReps X).obj U) ((famReps X).incl U ≫ inertHom X l) ≅
      Pi.eval (V.obj ((famReps X).obj U)).cat l ⋙
        glue (discDiagram V (X.2 l)) (U l) ⋙ (m l).chart.T :=
  NatIso.ofComponents
    (fun x => ((m l).lift.cocone.cell (D' := diskSingle ((discReps (X.2 l)).obj (U l)))
        (inertHom ((famReps X).obj U).1 l) _ _ (memberIncl_comp_inertHom U l)).app x ≪≫
      ((m l).chart.iso (U l)).app _ ≪≫
      (glue (discDiagram V (X.2 l)) (U l) ⋙ (m l).chart.T).mapIso
        ((projIso hV ((famReps X).obj U) l).app x))
    fun {x y} u => read_square
      (((m l).lift.cocone.cell (D' := diskSingle ((discReps (X.2 l)).obj (U l)))
        (inertHom ((famReps X).obj U).1 l) _ _ (memberIncl_comp_inertHom U l)).hom.naturality u)
      (((m l).chart.iso (U l)).hom.naturality _)
      (map_square (glue (discDiagram V (X.2 l)) (U l) ⋙ (m l).chart.T)
        ((projIso hV ((famReps X).obj U) l).hom.naturality u))
where
  read_square {A : Type (w + 1)} [Category.{w} A] {a a' b b' c c' d d' : A} {f : a ⟶ a'}
      {p : a ⟶ b} {p' : a' ⟶ b'} {g : b ⟶ b'} {q : b ⟶ c} {q' : b' ⟶ c'} {h : c ⟶ c'}
      {r : c ⟶ d} {r' : c' ⟶ d'} {j : d ⟶ d'} (h₁ : f ≫ p' = p ≫ g) (h₂ : g ≫ q' = q ≫ h)
      (h₃ : h ≫ r' = r ≫ j) : f ≫ p' ≫ q' ≫ r' = (p ≫ q ≫ r) ≫ j := by
    rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
    simp only [Category.assoc]

theorem coord_inv_eq {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (P : A ⥤ B)
    {a a' : A} (πA : a ≅ a') {b b₀ b₁ : B} (πB : b₀ ≅ b) (sq : b₀ ≅ b₁) (e : b₁ = P.obj a) :
    eqToHom e.symm ≫ sq.inv ≫ πB.hom =
      P.map πA.hom ≫ (πB.symm ≪≫ sq ≪≫ eqToIso e ≪≫ P.mapIso πA).inv := by
  simp [← P.map_comp_assoc]

/-- The readings of the legs are compatible with the inclusions. -/
theorem readLeg_natural {U U' : ∀ l, SmoothDiscs (smallCopy (X.2 l))} (h : ∀ l, U l ≤ U' l)
    (l₀ : Fin X.1)
    (w' : memberwise (fun l => discHom (h l)) ≫ (famReps X).incl U' ≫ inertHom X l₀ =
      (famReps X).incl U ≫ inertHom X l₀)
    (x : (V.obj ((famReps X).obj U)).total) :
    ((m l₀).lift.cocone.cell (D := (famReps X).obj U) (D' := (famReps X).obj U')
        (memberwise fun l => discHom (h l)) _ _ w').hom.app x ≫
        (readLeg m hV U' l₀).hom.app _ =
      (readLeg m hV U l₀).hom.app x ≫
        (m l₀).chart.T.map (glueArrow (F := discDiagram V (X.2 l₀)) (homOfLE (h l₀)) (x l₀)).hom ≫
        (m l₀).chart.T.map ((glue (discDiagram V (X.2 l₀)) (U' l₀)).map
          (coordIso hV (fun l => ((discReps (X.2 l)).obj (U l)).2)
            (fun l => ((discReps (X.2 l)).obj (U' l)).2) (fun l => discHom (h l)) l₀ x).inv) := by
  let L := (m l₀).lift.cocone
  let a : ((famReps X).obj U).1 ⟶ ((famReps X).obj U').1 := memberwise fun l => discHom (h l)
  let πU := inertHom ((famReps X).obj U).1 l₀
  let πV := inertHom ((famReps X).obj U').1 l₀
  let s := Mfld2Op.singleHom (discHom (h l₀))
  have hsq : a ≫ πV = πU ≫ s := memberwise_comp_inertHom (fun l => discHom (h l)) l₀
  let S := coordSquare (V := V) (fun l => ((discReps (X.2 l)).obj (U l)).2)
    (fun l => ((discReps (X.2 l)).obj (U' l)).2) (fun l => discHom (h l)) l₀
  have hq : (a ≫ πV) ≫ Mfld2Op.singleHom ((discReps (X.2 l₀)).incl (U' l₀)) =
      (famReps X).incl U ≫ inertHom X l₀ := by
    rw [Category.assoc, memberIncl_comp_inertHom U' l₀]
    exact w'
  have h₁ := L.cell_comp (D' := (famReps X).obj U')
    (D'' := diskSingle ((discReps (X.2 l₀)).obj (U' l₀))) a πV (a ≫ πV) _ _ _ rfl
    (memberIncl_comp_inertHom U' l₀) w' hq x
  have h₂ := L.cell_comp (D' := diskSingle ((discReps (X.2 l₀)).obj (U l₀)))
    (D'' := diskSingle ((discReps (X.2 l₀)).obj (U' l₀))) πU s (a ≫ πV)
    (Mfld2Op.singleHom ((discReps (X.2 l₀)).incl (U' l₀)))
    (Mfld2Op.singleHom ((discReps (X.2 l₀)).incl (U l₀))) _ hsq.symm
    (singleHom_comp_eq (discHom_incl (h l₀))) (memberIncl_comp_inertHom U l₀) hq x
  have h₃ := ((m l₀).chart.iso (U' l₀)).hom.naturality (S.inv.app x)
  have h₄ := (m l₀).chart.iso_natural (h l₀)
    (((V.diskFunctor.map ((famReps X).obj U) (diskSingle ((discReps (X.2 l₀)).obj (U l₀)))).obj
      ⟨πU⟩).obj x)
  have h₅ := congrArg (fun t => (m l₀).chart.T.map t)
    (glueArrow_natural (F := discDiagram V (X.2 l₀)) (homOfLE (h l₀))
      ((projIso hV ((famReps X).obj U) l₀).hom.app x))
  exact read_paste (L.leg _ _) (glue (discDiagram V (X.2 l₀)) (U' l₀) ⋙ (m l₀).chart.T)
    h₁ h₂ (((V.diskFunctor.mapComp (D := (famReps X).obj U)
      (D' := diskSingle ((discReps (X.2 l₀)).obj (U l₀)))
      (D'' := diskSingle ((discReps (X.2 l₀)).obj (U' l₀))) πU s (a ≫ πV)
      hsq.symm).app x).hom_inv_id) h₃
    h₄ ((((m l₀).chart.T.map_comp _ _).symm.trans h₅).trans ((m l₀).chart.T.map_comp _ _))
    (coord_inv_eq ((V.surfaceMap ((discReps (X.2 l₀)).obj (U l₀))
        ((discReps (X.2 l₀)).obj (U' l₀))).obj ⟨discHom (h l₀)⟩)
      ((projIso hV ((famReps X).obj U) l₀).app x)
      ((projIso hV ((famReps X).obj U') l₀).app _)
      ((V.eval ((discReps (X.2 l₀)).obj (U' l₀))).mapIso (S.app x)) _)
where
  read_paste {A C B : Type (w + 1)} [Category.{w} A] [Category.{w} C] [Category.{w} B]
      (L : A ⥤ B) (GT : C ⥤ B) {b₀ b₁ m₀ i₀ t₀ : B} {aq a₁ a₂ : A} {e₀ e₁ e₂ p q : C}
      {ca : b₀ ⟶ b₁} {cV : b₁ ⟶ L.obj a₁} {cU : b₀ ⟶ m₀} {cs : m₀ ⟶ L.obj a₂}
      {cq : b₀ ⟶ L.obj aq} {c₁ : aq ⟶ a₁} {c₂ : aq ⟶ a₂} {c₂' : a₂ ⟶ aq}
      {isV : L.obj a₁ ⟶ GT.obj e₁} {isV' : L.obj a₂ ⟶ GT.obj e₂} {isU : m₀ ⟶ i₀}
      {arr : i₀ ⟶ GT.obj e₀} {eqT : e₀ ⟶ e₂} {sq : e₂ ⟶ e₁} {πV : e₁ ⟶ p}
      {πT : i₀ ⟶ t₀} {arr' : t₀ ⟶ GT.obj q} {Pπ : e₀ ⟶ q} {ci : q ⟶ p}
      (h₁ : ca ≫ cV = cq ≫ L.map c₁) (h₂ : cU ≫ cs = cq ≫ L.map c₂) (hc : c₂ ≫ c₂' = 𝟙 aq)
      (h₃ : L.map (c₂' ≫ c₁) ≫ isV = isV' ≫ GT.map sq)
      (h₄ : cs ≫ isV' = isU ≫ arr ≫ GT.map eqT) (h₅ : πT ≫ arr' = arr ≫ GT.map Pπ)
      (h₆ : eqT ≫ sq ≫ πV = Pπ ≫ ci) :
      ca ≫ cV ≫ isV ≫ GT.map πV = (cU ≫ isU ≫ πT) ≫ arr' ≫ GT.map ci := by
    have hm : L.map c₁ = L.map c₂ ≫ L.map (c₂' ≫ c₁) := by
      rw [← L.map_comp, ← Category.assoc, hc, Category.id_comp]
    rw [reassoc_of% h₁, hm, Category.assoc, ← reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄,
      ← GT.map_comp, ← GT.map_comp, h₆, GT.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h₅]

/-- The cocone of the members, on the unions of smooth discs. -/
abbrev famCocone : (famReps X).Cocone V.diskFunctor (valueFam m).total :=
  ((famReps X).restriction V.diskFunctor (valueFam m).total).obj (familyCocone m).cocone

/-- On tuples the cocone of the members is the product of the functors that read them. -/
def readIso : interpret hV (famCocone m) ≅ famQ ⋙ Functor.pi fun l => (m l).chart.T :=
  NatIso.ofComponents (fun φ => Pi.isoMk fun l =>
      (readLeg m hV (tupleBase φ) l).app fun l => (φ l).fiber)
    fun {φ φ'} b => funext fun l => by
      have h₁ := readLeg_natural m hV (fun l => leOfHom (b l).base) l
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (tupleHom_incl b)))
        (fun l => (φ l).fiber)
      have h₂ := (readLeg m hV (tupleBase φ') l).hom.naturality (tupleStep hV b)
      have h₃ : (invertedArrows (discDiagram V (X.2 l))).Q.map (b l) =
          (glueArrow (F := discDiagram V (X.2 l)) (b l).base (φ l).fiber).hom ≫
            (glue (discDiagram V (X.2 l)) (φ' l).base).map (b l).fiber :=
        (congrArg _ (arrow_eq_comp_vert (b l).base (b l).fiber)).trans
          ((invertedArrows (discDiagram V (X.2 l))).Q.map_comp _ _)
      exact square_paste (m l).chart.T (glue (discDiagram V (X.2 l)) (φ' l).base) h₁ h₂
        (coordIso hV (fun l => ((discReps (X.2 l)).obj (φ l).base).2)
          (fun l => ((discReps (X.2 l)).obj (φ' l).base).2)
          (fun l => discHom (leOfHom (b l).base)) l fun l => (φ l).fiber).inv_hom_id h₃
where
  square_paste {A C B : Type _} [Category A] [Category C] [Category B] (T : C ⥤ B) (G : A ⥤ C)
      {q r z : A} {g : C} {p₀ p₁ p₂ : B} {ca : p₀ ⟶ p₁} {st : p₁ ⟶ p₂}
      {ru : p₂ ⟶ T.obj (G.obj z)} {ra : p₁ ⟶ T.obj (G.obj q)} {rx : p₀ ⟶ T.obj g}
      {ta : g ⟶ G.obj r} {ci : r ⟶ q} {co : q ⟶ r} {f : r ⟶ z} {Qb : g ⟶ G.obj z}
      (h₁ : ca ≫ ra = rx ≫ T.map ta ≫ T.map (G.map ci))
      (h₂ : st ≫ ru = ra ≫ T.map (G.map (co ≫ f))) (hc : ci ≫ co = 𝟙 r)
      (h₃ : Qb = ta ≫ G.map f) :
      (ca ≫ st) ≫ ru = rx ≫ T.map Qb := by
    rw [Category.assoc, h₂, reassoc_of% h₁, ← T.map_comp, ← G.map_comp, ← Category.assoc ci, hc,
      Category.id_comp, ← T.map_comp, ← h₃]

end FamPseudo

end FactorizationHomology.Bridge

end

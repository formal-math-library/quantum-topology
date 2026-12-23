/-
One-member families of unions of planes and the projections to members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Shrink
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Diagram
import Canon.Lemmas.FactorizationHomology.SingleHom
import Canon.Lemmas.PrOperad.Inert

/-!
# One-member families

* `singleHom_id`, `singleHom_comp`, `continuous_singleHom`: one-member families are functorial.
* `inertHom X i`: the projection of a family to a member.
* `FamPseudo.surfaceFunctor`, `FamPseudo.surfaceStructure`: data on families of unions of planes
  give a functor on unions of planes with presentable linear values.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve

/-- The families of oriented surfaces. -/
abbrev SurfFam : Type (w + 2) :=
  OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)

/-- The families of unions of planes. -/
abbrev DiskFam : Type (w + 2) :=
  FamIn (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
    (Surface.IsDiskUnion false)

/-- The unions of planes. -/
abbrev DiskSurf : Type (w + 2) :=
  {K : Surface.{w + 1} false // K.IsDiskUnion false}

/-- Data on the families of unions of planes. -/
abbrev DiskPseudo (k : Type w) [CommRing k] :=
  FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
    (Surface.IsDiskUnion false)

/-- The one-member family of a surface. -/
abbrev surfSingle (M : Surface.{w + 1} false) : SurfFam.{w} :=
  Fam.singleObj _ _ M

/-- The one-member family of a union of planes. -/
abbrev diskSingle (K : DiskSurf.{w}) : DiskFam.{w} :=
  ⟨surfSingle K.1, fun _ => K.2⟩

variable {M N O : Surface.{w + 1} false}

theorem index_singleHom (f : M ⟶ N) (i : Fin 1) :
    Fam.Hom.index (Mfld2Op.singleHom f) i = some 0 :=
  Fam.Hom.index_ofCopies _ _ _ _ i

theorem slot_singleHom (f : M ⟶ N) {i : Fin 1} {j : Fin 1}
    (h : Fam.Hom.index (Mfld2Op.singleHom f) i = some j) :
    slot (Mfld2Op.singleHom f) h = f := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact slot_eq _ _ rfl

theorem singleHom_id (M : Surface.{w + 1} false) :
    Mfld2Op.singleHom (𝟙 M) = 𝟙 (surfSingle M) :=
  hom_ext_slots (funext fun i => (index_singleHom _ i).trans
    (congrArg some (Subsingleton.elim (0 : Fin 1) i))) fun i j hF hG => by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    exact (slot_singleHom _ hF).trans (slot_id hG).symm

theorem singleHom_comp (f : M ⟶ N) (g : N ⟶ O) :
    Mfld2Op.singleHom (f ≫ g) = Mfld2Op.singleHom f ≫ Mfld2Op.singleHom g :=
  hom_ext_slots (funext fun i => (index_singleHom _ i).trans
    (((Fam.Hom.index_comp _ _ i).trans (by
      rw [index_singleHom]
      exact index_singleHom g 0)).symm)) fun i j hF hG => by
    rw [slot_singleHom]
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ((slot_comp _ _ (index_singleHom f i) (index_singleHom g 0) hG).trans
      (congrArg₂ (· ≫ ·) (slot_singleHom f _) (slot_singleHom g _))).symm

theorem singleHom_comp_eq {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O} (w : f ≫ g = h) :
    Mfld2Op.singleHom f ≫ Mfld2Op.singleHom g = Mfld2Op.singleHom h :=
  w ▸ (singleHom_comp f g).symm

theorem continuous_singleHom :
    Continuous fun f : M ⟶ N => Mfld2Op.singleHom f :=
  continuous_of_slots (fun _ => some (0 : Fin 1)) (fun f => funext (index_singleHom f))
    fun i j hi => by
      obtain rfl := Option.some_injective _ hi
      exact continuous_id.congr fun f => (slot_singleHom f _).symm

/-- The projection of a family to a member exists. -/
theorem exists_inertHom (X : SurfFam.{w}) (i : Fin X.1) :
    ∃ F : X ⟶ surfSingle (X.2 i),
      Fam.Hom.index F = (fun l => if l = i then some 0 else none) ∧
      ∀ (h : Fam.Hom.index F i = some 0), slot F h = 𝟙 (X.2 i) := by
  obtain ⟨F, hF, hs⟩ := exists_hom_of_slots (X := X) (Y := surfSingle (X.2 i))
    (fun l => if l = i then some 0 else none)
    (fun l j h => eqToHom (congrArg X.2 (by
      by_contra hne
      rw [if_neg hne] at h
      exact Option.some_ne_none _ h.symm)))
    (fun l j h => Surface.Hom.injective (eqToHom _)) fun l l' hne j h h' => by
      exfalso
      by_cases hl : l = i
      · by_cases hl' : l' = i
        · exact hne (hl.trans hl'.symm)
        · rw [if_neg hl'] at h'
          exact Option.some_ne_none _ h'.symm
      · rw [if_neg hl] at h
        exact Option.some_ne_none _ h.symm
  exact ⟨F, hF, fun h => (hs i 0 (if_pos rfl) h).trans rfl⟩

/-- The projection of a family to a member. -/
def inertHom (X : SurfFam.{w}) (i : Fin X.1) : X ⟶ surfSingle (X.2 i) :=
  (exists_inertHom X i).choose

theorem index_inertHom (X : SurfFam.{w}) (i : Fin X.1) :
    Fam.Hom.index (inertHom X i) = fun l => if l = i then some 0 else none :=
  (exists_inertHom X i).choose_spec.1

theorem index_inertHom_self (X : SurfFam.{w}) (i : Fin X.1) :
    Fam.Hom.index (inertHom X i) i = some (0 : Fin 1) :=
  (congrFun (index_inertHom X i) i).trans (if_pos rfl)

theorem slot_inertHom (X : SurfFam.{w}) (i : Fin X.1)
    (h : Fam.Hom.index (inertHom X i) i = some 0) : slot (inertHom X i) h = 𝟙 (X.2 i) :=
  (exists_inertHom X i).choose_spec.2 h

namespace FamPseudo

variable {k : Type w} [CommRing k] (V : DiskPseudo.{w} k)

theorem pi_eqToHom_apply {I : Type*} {A : I → Type*} [∀ i, Category (A i)] {x y : ∀ i, A i}
    (h : x = y) (i : I) : (eqToHom h : x ⟶ y) i = eqToHom (congrFun h i) := by
  subst h
  rfl

/-- The value of a union of planes as the family of one category. -/
def diag (K : DiskSurf.{w}) :
    (V.value K.1 K.2).carrier ⥤ (V.obj (diskSingle K)).total :=
  Functor.pi' fun _ => 𝟭 _

/-- The only category of the family of a union of planes. -/
def eval (K : DiskSurf.{w}) :
    (V.obj (diskSingle K)).total ⥤ (V.value K.1 K.2).carrier :=
  Pi.eval (fun i => (V.obj (diskSingle K)).cat i) 0

theorem eval_diag_obj (K : DiskSurf.{w}) (y : (V.obj (diskSingle K)).total) :
    (V.diag K).obj ((V.eval K).obj y) = y :=
  funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem map_diag_eval {K : DiskSurf.{w}} {T : Type*} [Category T]
    (B : (V.obj (diskSingle K)).total ⥤ T) {y y' : (V.obj (diskSingle K)).total} (φ : y ⟶ y') :
    eqToHom (congrArg B.obj (V.eval_diag_obj K y).symm) ≫
        B.map ((V.diag K).map ((V.eval K).map φ)) =
      B.map φ ≫ eqToHom (congrArg B.obj (V.eval_diag_obj K y').symm) := by
  have h : eqToHom (V.eval_diag_obj K y).symm ≫ (V.diag K).map ((V.eval K).map φ) =
      φ ≫ eqToHom (V.eval_diag_obj K y').symm := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (congrArg (· ≫ φ 0) (pi_eqToHom_apply (V.eval_diag_obj K y).symm 0)).trans ?_
    refine Eq.trans ?_
      (congrArg (φ 0 ≫ ·) (pi_eqToHom_apply (V.eval_diag_obj K y').symm 0).symm)
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have := congrArg B.map h
  rwa [B.map_comp, B.map_comp, eqToHom_map, eqToHom_map] at this

theorem map_square {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {a b c d : A} {p : a ⟶ b}
    {q : b ⟶ c} {r : a ⟶ d} {s : d ⟶ c} (h : p ≫ q = r ≫ s) :
    F.map p ≫ F.map q = F.map r ≫ F.map s := by
  rw [← F.map_comp, h, F.map_comp]

theorem map_retract {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {a b : A} {p : a ⟶ b}
    {q : b ⟶ a} (h : p ≫ q = 𝟙 a) : F.map p ≫ F.map q = 𝟙 (F.obj a) := by
  rw [← F.map_comp, h, F.map_id]

/-- The functors of the morphisms of unions of planes. -/
def surfaceMap (K K' : DiskSurf.{w}) :
    FundamentalGroupoid (K.1 ⟶ K'.1) ⥤
      ((V.value K.1 K.2).carrier ⥤ (V.value K'.1 K'.2).carrier) :=
  FundamentalGroupoid.map ⟨fun f => Mfld2Op.singleHom f, continuous_singleHom⟩ ⋙
    V.diskFunctor.map (diskSingle K) (diskSingle K') ⋙
      (Functor.whiskeringLeft _ _ _).obj (V.diag K) ⋙
        (Functor.whiskeringRight _ _ _).obj (V.eval K')

/-- The comparison for a composite of morphisms of unions of planes. -/
def surfaceComp {K K' K'' : DiskSurf.{w}} (f : K.1 ⟶ K'.1) (g : K'.1 ⟶ K''.1) (h : K.1 ⟶ K''.1)
    (w : f ≫ g = h) : (V.surfaceMap K K'').obj ⟨h⟩ ≅
      (V.surfaceMap K K').obj ⟨f⟩ ⋙ (V.surfaceMap K' K'').obj ⟨g⟩ :=
  NatIso.ofComponents
    (fun x => (V.eval K'').mapIso ((V.diskFunctor.mapComp (D := diskSingle K)
        (D' := diskSingle K') (D'' := diskSingle K'') (Mfld2Op.singleHom f)
        (Mfld2Op.singleHom g) (Mfld2Op.singleHom h) (singleHom_comp_eq w)).app
          ((V.diag K).obj x)) ≪≫
      eqToIso (congrArg (fun y => (V.eval K'').obj
        (((V.diskFunctor.map (diskSingle K') (diskSingle K'')).obj ⟨Mfld2Op.singleHom g⟩).obj y))
          (V.eval_diag_obj K' _).symm))
    fun {x x'} u => by
      let B := (V.diskFunctor.map (diskSingle K') (diskSingle K'')).obj ⟨Mfld2Op.singleHom g⟩ ⋙
        V.eval K''
      let A := (V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨Mfld2Op.singleHom f⟩
      let c := V.diskFunctor.mapComp (D := diskSingle K) (D' := diskSingle K')
        (D'' := diskSingle K'') (Mfld2Op.singleHom f) (Mfld2Op.singleHom g)
        (Mfld2Op.singleHom h) (singleHom_comp_eq w)
      have h₁ := map_square (V.eval K'') (c.hom.naturality ((V.diag K).map u))
      have h₂ := V.map_diag_eval B (A.map ((V.diag K).map u))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans
          (Category.assoc _ _ _).symm)))

theorem surfaceComp_app {K K' K'' : DiskSurf.{w}} (f : K.1 ⟶ K'.1) (g : K'.1 ⟶ K''.1)
    (h : K.1 ⟶ K''.1) (w : f ≫ g = h) (x : (V.value K.1 K.2).carrier) :
    (V.surfaceComp f g h w).hom.app x = (V.eval K'').map
      ((V.diskFunctor.mapComp (D := diskSingle K) (D' := diskSingle K') (D'' := diskSingle K'')
        (Mfld2Op.singleHom f) (Mfld2Op.singleHom g) (Mfld2Op.singleHom h)
        (singleHom_comp_eq w)).hom.app ((V.diag K).obj x)) ≫
      eqToHom (congrArg (fun y => (V.eval K'').obj
        (((V.diskFunctor.map (diskSingle K') (diskSingle K'')).obj ⟨Mfld2Op.singleHom g⟩).obj y))
          (V.eval_diag_obj K' _).symm) :=
  rfl

theorem left_conj {A : Type _} [Category A] {a b c d d' e : A} {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ d}
    {s : d ⟶ c} {s' : d' ⟶ e} {u : d ⟶ d'} {v : c ⟶ e} (h : p ≫ q = r ≫ s)
    (h' : u ≫ s' = s ≫ v) : p ≫ q ≫ v = (r ≫ u) ≫ s' := by
  rw [← Category.assoc, h, Category.assoc, ← h', Category.assoc]

theorem eq_natural_map {C : Type*} [Category C] {A B : Type*} [Category A] [Category B]
    {F G : A ⥤ B} (η : F ⟶ G) (H : B ⥤ C)
    {y z : A} (h : y = z) : eqToHom (congrArg (fun v => H.obj (F.obj v)) h) ≫ H.map (η.app z) =
      H.map (η.app y) ≫ eqToHom (congrArg (fun v => H.obj (G.obj v)) h) := by
  subst h
  simp

theorem assoc_conj' {A B C : Type*} [Category A] [Category B] [Category C] (H : A ⥤ B)
    (F : C ⥤ B) {a₀ a₁ : A} {c₀ c₁ c₂ : C} {b₀ b₁ b₄ b₆ : B} {P : b₀ ⟶ H.obj a₀} {m : a₀ ⟶ a₁}
    {Q : b₀ ⟶ b₁} {R : b₁ ⟶ H.obj a₁} {u : H.obj a₀ ⟶ F.obj c₀} {mm : c₀ ⟶ c₁}
    {v' : b₁ ⟶ b₄} {R' : b₄ ⟶ b₆} {e₁ : H.obj a₁ = F.obj c₁} {e₂ : H.obj a₁ = b₆}
    (key : P ≫ H.map m = Q ≫ R) (h₁ : u ≫ F.map mm = H.map m ≫ eqToHom e₁)
    (h₂ : v' ≫ R' = R ≫ eqToHom e₂) (he : c₁ = c₂) (ht : b₆ = F.obj c₂) :
    (P ≫ u) ≫ F.map (mm ≫ eqToHom he) = (Q ≫ v') ≫ R' ≫ eqToHom ht := by
  subst he ht
  rw [eqToHom_refl, Category.comp_id, Category.assoc, h₁, reassoc_of% key, Category.assoc,
    reassoc_of% h₂, eqToHom_trans]

theorem unit_conj₂ {A : Type*} [Category A] {a b c : A} {p : a ⟶ b} {q : b ⟶ a} {u : b ⟶ c}
    {q' : c ⟶ a} {v : a ⟶ a} (key : p ≫ q = 𝟙 a) (h : u ≫ q' = q ≫ v) (hv : v = 𝟙 a) :
    (p ≫ u) ≫ q' = 𝟙 a := by
  rw [Category.assoc, h, hv, Category.comp_id, key]

theorem mapId_comp_eq (V : DiskPseudo.{w} k) {K K' : DiskSurf.{w}}
    {e : (diskSingle K).1 ⟶ (diskSingle K).1} (he : e = 𝟙 _)
    (g : (diskSingle K).1 ⟶ (diskSingle K').1) (h : e ≫ g = g)
    (x : (V.obj (diskSingle K)).total) :
    (V.diskFunctor.mapComp e g g h).hom.app x ≫
      ((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨g⟩).map
        ((eqToIso (congrArg (fun t => (V.diskFunctor.map (diskSingle K) (diskSingle K)).obj ⟨t⟩)
          he) ≪≫ V.diskFunctor.mapId (diskSingle K)).hom.app x) = 𝟙 _ := by
  subst he
  simp only [eqToIso_refl, Iso.refl_trans]
  exact V.diskFunctor.mapId_comp g x

theorem mapComp_id_eq (V : DiskPseudo.{w} k) {K K' : DiskSurf.{w}}
    {e : (diskSingle K').1 ⟶ (diskSingle K').1} (he : e = 𝟙 _)
    (f : (diskSingle K).1 ⟶ (diskSingle K').1) (h : f ≫ e = f)
    (x : (V.obj (diskSingle K)).total) :
    (V.diskFunctor.mapComp f e f h).hom.app x ≫
      (eqToIso (congrArg (fun t => (V.diskFunctor.map (diskSingle K') (diskSingle K')).obj ⟨t⟩)
        he) ≪≫ V.diskFunctor.mapId (diskSingle K')).hom.app
          (((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨f⟩).obj x) = 𝟙 _ := by
  subst he
  simp only [eqToIso_refl, Iso.refl_trans]
  exact V.diskFunctor.mapComp_id f x

/-- The data on families give a functor on unions of planes. -/
def surfaceFunctor : DiskFunctor.{w, w + 1} (Surface.continuous_comp.{w + 1} false)
    (Surface.IsDiskUnion false) where
  obj K := Cat.of (V.value K.1 K.2).carrier
  map := V.surfaceMap
  mapId K := NatIso.ofComponents
    (fun x => (V.eval K).mapIso ((eqToIso (congrArg
      (fun t => (V.diskFunctor.map (diskSingle K) (diskSingle K)).obj ⟨t⟩) (singleHom_id K.1)) ≪≫
        V.diskFunctor.mapId (diskSingle K)).app ((V.diag K).obj x)))
    fun {x x'} u => by
      let c := eqToIso (congrArg (fun t => (V.diskFunctor.map (diskSingle K) (diskSingle K)).obj
        ⟨t⟩) (singleHom_id K.1)) ≪≫ V.diskFunctor.mapId (diskSingle K)
      have h₁ := map_square (V.eval K) (c.hom.naturality ((V.diag K).map u))
      exact h₁
  mapComp f g h w := V.surfaceComp f g h w
  mapComp_left {K K' K'' f f'} α g {h h'} w w' x := by
    have key := map_square (V.eval K'') (V.diskFunctor.mapComp_left
      (D := diskSingle K) (D' := diskSingle K') (D'' := diskSingle K'')
      (α.map continuous_singleHom) (Mfld2Op.singleHom g)
      (singleHom_comp_eq w) (singleHom_comp_eq w') ((V.diag K).obj x))
    have hp : (pathPostcomp (Surface.continuous_comp.{w + 1} false) α g w w').map
        continuous_singleHom = pathPostcomp
          (fun X Y Z => OperadicNerve.Fam.continuous_comp_hom X Y Z) (α.map continuous_singleHom)
          (Mfld2Op.singleHom g) (singleHom_comp_eq w)
          (singleHom_comp_eq w') :=
      Path.ext (funext fun t => singleHom_comp (α t) g)
    rw [← hp] at key
    exact left_conj key (V.map_diag_eval
      ((V.diskFunctor.map (diskSingle K') (diskSingle K'')).obj ⟨Mfld2Op.singleHom g⟩ ⋙
        V.eval K'') _)
  mapComp_right {K K' K''} f {g g'} β {h h'} w w' x := by
    have key := map_square (V.eval K'') (V.diskFunctor.mapComp_right
      (D := diskSingle K) (D' := diskSingle K') (D'' := diskSingle K'')
      (Mfld2Op.singleHom f) (β.map continuous_singleHom)
      (singleHom_comp_eq w) (singleHom_comp_eq w') ((V.diag K).obj x))
    have hp : (pathPrecomp (Surface.continuous_comp.{w + 1} false) f β w w').map
        continuous_singleHom = pathPrecomp
          (fun X Y Z => OperadicNerve.Fam.continuous_comp_hom X Y Z) (Mfld2Op.singleHom f)
          (β.map continuous_singleHom) (singleHom_comp_eq w)
          (singleHom_comp_eq w') :=
      Path.ext (funext fun t => singleHom_comp f (β t))
    rw [← hp] at key
    exact left_conj key (eq_natural_map
      ((V.diskFunctor.map (diskSingle K') (diskSingle K'')).map
        (Path.Homotopic.Quotient.mk (β.map continuous_singleHom))) (V.eval K'')
      (V.eval_diag_obj K' (((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj
        ⟨Mfld2Op.singleHom f⟩).obj ((V.diag K).obj x))).symm)
  mapComp_assoc {K₀ K₁ K₂ K₃} f g h fg gh e h₁ h₂ h₃ h₄ x := by
    subst h₁ h₂ h₃
    have key := map_square (V.eval K₃) (V.diskFunctor.mapComp_assoc
      (D₀ := diskSingle K₀) (D₁ := diskSingle K₁) (D₂ := diskSingle K₂) (D₃ := diskSingle K₃)
      (Mfld2Op.singleHom f) (Mfld2Op.singleHom g) (Mfld2Op.singleHom h)
      (Mfld2Op.singleHom (f ≫ g)) (Mfld2Op.singleHom (g ≫ h)) (Mfld2Op.singleHom ((f ≫ g) ≫ h))
      (singleHom_comp f g).symm (singleHom_comp g h).symm (singleHom_comp _ h).symm
      (by rw [← singleHom_comp, Category.assoc]) ((V.diag K₀).obj x))
    refine (congrArg₂ (fun a b => a ≫ ((V.surfaceMap K₂ K₃).obj ⟨h⟩).map b)
      (V.surfaceComp_app (f ≫ g) h _ rfl x) (V.surfaceComp_app f g _ rfl x)).trans
        ((assoc_conj' ((V.diskFunctor.map (diskSingle K₂) (diskSingle K₃)).obj
      ⟨Mfld2Op.singleHom h⟩ ⋙ V.eval K₃) ((V.surfaceMap K₂ K₃).obj ⟨h⟩) key
      (V.map_diag_eval ((V.diskFunctor.map (diskSingle K₂) (diskSingle K₃)).obj
        ⟨Mfld2Op.singleHom h⟩ ⋙ V.eval K₃) _)
      (e₂ := congrArg (fun v => (V.eval K₃).obj
        (((V.diskFunctor.map (diskSingle K₂) (diskSingle K₃)).obj ⟨Mfld2Op.singleHom h⟩).obj
          (((V.diskFunctor.map (diskSingle K₁) (diskSingle K₂)).obj ⟨Mfld2Op.singleHom g⟩).obj v)))
        (V.eval_diag_obj K₁ (((V.diskFunctor.map (diskSingle K₀) (diskSingle K₁)).obj
          ⟨Mfld2Op.singleHom f⟩).obj ((V.diag K₀).obj x))).symm)
      ?_ _ _).trans
        (congrArg₂ (· ≫ ·) (V.surfaceComp_app f (g ≫ h) _ h₄ x).symm
          (V.surfaceComp_app g h _ rfl (((V.surfaceMap K₀ K₁).obj ⟨f⟩).obj x)).symm))
    exact eq_natural_map (V.diskFunctor.mapComp (D := diskSingle K₁)
        (D' := diskSingle K₂) (D'' := diskSingle K₃) (Mfld2Op.singleHom g) (Mfld2Op.singleHom h)
        (Mfld2Op.singleHom (g ≫ h)) (singleHom_comp g h).symm).hom (V.eval K₃)
        (V.eval_diag_obj K₁ (((V.diskFunctor.map (diskSingle K₀) (diskSingle K₁)).obj
          ⟨Mfld2Op.singleHom f⟩).obj ((V.diag K₀).obj x))).symm
  mapId_comp {K K'} g x := by
    have key := map_retract (V.eval K') (mapId_comp_eq V (K := K) (K' := K')
      (singleHom_id K.1) (Mfld2Op.singleHom g) (by rw [← singleHom_comp, Category.id_comp])
      ((V.diag K).obj x))
    exact unit_conj₂ key (V.map_diag_eval
      ((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨Mfld2Op.singleHom g⟩ ⋙
        V.eval K') ((eqToIso (congrArg
          (fun t => (V.diskFunctor.map (diskSingle K) (diskSingle K)).obj ⟨t⟩)
            (singleHom_id K.1)) ≪≫ V.diskFunctor.mapId (diskSingle K)).hom.app
              ((V.diag K).obj x))) (eqToHom_refl _ rfl)
  mapComp_id {K K'} f x := by
    have key := map_retract (V.eval K') (mapComp_id_eq V (K := K) (K' := K')
      (singleHom_id K'.1) (Mfld2Op.singleHom f) (by rw [← singleHom_comp, Category.comp_id])
      ((V.diag K).obj x))
    exact unit_conj₂ key (eq_natural_map
      (eqToIso (congrArg (fun t => (V.diskFunctor.map (diskSingle K') (diskSingle K')).obj ⟨t⟩)
        (singleHom_id K'.1)) ≪≫ V.diskFunctor.mapId (diskSingle K')).hom (V.eval K')
      (V.eval_diag_obj K' (((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj
        ⟨Mfld2Op.singleHom f⟩).obj ((V.diag K).obj x))).symm) (eqToHom_refl _ rfl)

theorem surfaceMap_obj_cocontinuous {K K' : DiskSurf.{w}} (a : K.1 ⟶ K'.1) :
    ((V.surfaceMap K K').obj ⟨a⟩).Additive ∧ ((V.surfaceMap K K').obj ⟨a⟩).Linear k ∧
      PreservesColimitsOfSize.{w, w} ((V.surfaceMap K K').obj ⟨a⟩) := by
  obtain ⟨x⟩ := nonempty_carrier (V.value K.1 K.2)
  have hs : PrTensor.single (C := fun _ : Fin 1 => (V.value K.1 K.2).carrier) (fun _ => x) 0 =
      V.diag K := Functor.pi_ext _ _ fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact single_comp_eval_self _ _
  have key := PrOp.Fam.Hom.additive_linear_preservesColimits_single_comp
    ((V.val (diskSingle K) (diskSingle K')).obj ⟨Mfld2Op.singleHom a⟩) (i := (0 : Fin 1))
    (j := (0 : Fin 1)) ((congrFun (V.index_val _) _).trans (index_singleHom a _)) fun _ => x
  change (V.diag K ⋙ (V.diskFunctor.map (diskSingle K) (diskSingle K')).obj
        ⟨Mfld2Op.singleHom a⟩ ⋙ V.eval K').Additive ∧
    (V.diag K ⋙ (V.diskFunctor.map (diskSingle K) (diskSingle K')).obj
        ⟨Mfld2Op.singleHom a⟩ ⋙ V.eval K').Linear k ∧
    PreservesColimitsOfSize.{w, w} (V.diag K ⋙
      (V.diskFunctor.map (diskSingle K) (diskSingle K')).obj
        ⟨Mfld2Op.singleHom a⟩ ⋙ V.eval K')
  rw [← hs]
  exact key

/-- The linear structure of the functor on unions of planes. -/
def surfaceStructure : V.surfaceFunctor.LinearStructure k where
  preadditive K := (V.value K.1 K.2).preadditive
  linear K := (V.value K.1 K.2).linear
  isLocallyPresentable K := (V.value K.1 K.2).isLocallyPresentable
  map_additive a := (V.surfaceMap_obj_cocontinuous a).1
  map_linear a := (V.surfaceMap_obj_cocontinuous a).2.1
  map_preservesColimits a := (V.surfaceMap_obj_cocontinuous a).2.2

end FamPseudo

end FactorizationHomology.Bridge

end

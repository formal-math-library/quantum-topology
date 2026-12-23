import Canon.InfinityCat.OperadFibration
import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule

/-!
# Tests of the fibrations of ∞-operads

* Isofibrations. Identities of ∞-categories are isofibrations and isofibrations compose. For a
  class `W` of maps of pointed finite sets that contains the identities and is closed under
  composition, the inclusion of its simplicial subset into `N(Fin_*)` is an isofibration exactly
  when `W` contains the isomorphisms; the maps that keep every point in place give an inner
  fibration between ∞-categories that is not an isofibration, since the exchange of the two
  points of `⟨2⟩` does not lift. The nerve of the parity functor from the natural numbers to the
  free-living isomorphism is not an isofibration either: every edge lifts, but the isomorphism
  has no invertible lift. The notion agrees with `SSet.IsIsofibration` between
  quasi-categories.
* Fibrations of ∞-operads. Identities are fibrations and fibrations compose. The fibrations onto
  the commutative ∞-operad are the structure maps that are isofibrations; so the trivial
  ∞-operad, and every simplicial subset of `N(Fin_*)` cut out by a class of maps that contains
  the inert maps and is closed under composition, is fibred over the commutative ∞-operad, and
  the trivial ∞-operad is fibred over every such subset whose class can be cancelled along the
  inert maps. Three maps over `N(Fin_*)` fail: a map of ∞-operads that is an inner fibration but
  not an isofibration, an isofibration that does not send inert edges to inert edges, and a map
  with all the lifting properties whose target is not an ∞-category.
* The notion agrees with `SSet.IsFibrationOfOperads`, stated over the other nerve of the category
  of pointed finite sets.
-/

namespace InfinityCat

universe u

open CategoryTheory SSet Simplicial Opposite

variable {C D E : SSet.{u}}

/-! ### Isofibrations -/

/-- The identity of an ∞-category is an isofibration. -/
theorem isIsofibration_id [Quasicategory C] : IsIsofibration (𝟙 C) :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ _ f hf => ⟨_, f, hf, rfl⟩⟩

/-- Isofibrations compose. -/
theorem IsIsofibration.comp {F : C ⟶ D} {G : D ⟶ E} (hF : IsIsofibration F)
    (hG : IsIsofibration G) : IsIsofibration (F ≫ G) := by
  obtain ⟨hC, -, hF', hF⟩ := hF
  obtain ⟨-, hE, hG', hG⟩ := hG
  refine ⟨hC, hE, ⟨innerFibrations.comp_mem _ _ hF'.mem hG'.mem⟩, fun x z f hf => ?_⟩
  obtain ⟨y', e₁, he₁, h₁⟩ := hG (F.app _ x) z f hf
  obtain ⟨x', e₂, he₂, h₂⟩ := hF x y' e₁ he₁
  exact ⟨x', e₂, he₂, (congrArg (G.app _) h₂).trans h₁⟩

/-- An isofibration is a map between ∞-categories. -/
theorem quasicategory_of_isIsofibration {F : C ⟶ D} (hF : IsIsofibration F) :
    Quasicategory C ∧ Quasicategory D :=
  ⟨hF.1, hF.2.1⟩

/-- The notion agrees with `SSet.IsIsofibration`, the inner fibrations along which invertible
edges lift, for maps between quasi-categories. -/
theorem isIsofibration_iff_sset (F : C ⟶ D) :
    IsIsofibration F ↔ Quasicategory C ∧ Quasicategory D ∧ SSet.IsIsofibration F := by
  constructor
  · rintro ⟨hC, hD, hi, hl⟩
    refine ⟨hC, hD, hi.mem, fun x e he ⟨I⟩ => ?_⟩
    obtain ⟨x', e', ⟨I'⟩, h⟩ := hl x (D.δ 0 e) (Edge.mk e he rfl) ⟨I.ofEq rfl⟩
    exact ⟨e'.edge, e'.src_eq, h, ⟨I'.ofEq rfl⟩⟩
  · rintro ⟨hC, hD, hi, hl⟩
    refine ⟨hC, hD, ⟨hi⟩, fun x y f ⟨I⟩ => ?_⟩
    obtain ⟨e', h₁, h₂, ⟨I'⟩⟩ := hl x f.edge f.src_eq ⟨I.ofEq rfl⟩
    exact ⟨C.δ 0 e', Edge.mk e' h₁ rfl, ⟨I'.ofEq rfl⟩, h₂⟩

/-- For a class `W` of maps that contains the identities and is closed under composition, the
inclusion of its simplicial subset into `N(Fin_*)` is an isofibration exactly when `W` contains
all isomorphisms. -/
theorem isIsofibration_arrows_ι_iff (W : MorphismProperty FinPtd.{u})
    (hid : ∀ a : FinPtd.{u}, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)) :
    IsIsofibration (NFin.arrows W).ι ↔ ∀ {a b : FinPtd.{u}} (f : a ⟶ b), IsIso f → W f := by
  have hq : Quasicategory (NFin.arrows W : SSet.{u}) :=
    (NFin.arrows.quasicategory_iff hid).2 hcomp
  constructor
  · rintro ⟨-, -, -, h⟩ a b f hf
    obtain ⟨x', e, -, he⟩ := h ⟨nerveEquiv.symm a, NFin.arrows.vertex_mem hid _⟩
      (nerveEquiv.symm b) (nerve.edgeMk f) (nerve.nonempty_invStruct_edgeMk f)
    have hmem := (NFin.arrows.mem_one_iff hid _).1 e.edge.2
    rw [show e.edge.1 = ComposableArrows.mk₁ f from he] at hmem
    exact hmem
  · intro hiso
    exact ⟨hq, (inferInstance : Quasicategory (nerve FinPtd.{u})),
      innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) _,
      fun x _ f ⟨I⟩ => NFin.arrows.exists_invStruct_lift hid hiso x f I⟩

/-- The inclusion of the simplicial subset of a class `W` into that of a larger class `W'` is
an isofibration, if both classes contain the identities and are closed under composition and
`W` contains all isomorphisms. -/
theorem isIsofibration_homOfLE {W W' : MorphismProperty FinPtd.{u}}
    (hid : ∀ a : FinPtd.{u}, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g))
    (hiso : ∀ {a b : FinPtd.{u}} (f : a ⟶ b), IsIso f → W f)
    (hle : ∀ ⦃a b : FinPtd.{u}⦄ (f : a ⟶ b), W f → W' f)
    (hcomp' : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W' f → W' g → W' (f ≫ g)) :
    IsIsofibration (Subcomplex.homOfLE (NFin.arrows.mono hle)) :=
  ⟨(NFin.arrows.quasicategory_iff hid).2 hcomp,
    (NFin.arrows.quasicategory_iff fun a => hle _ (hid a)).2 hcomp',
    NFin.arrows.innerFibration_homOfLE hid hcomp _,
    fun x _ f ⟨I⟩ => NFin.arrows.exists_invStruct_lift_homOfLE hid hiso _ x f I⟩

/-- The inclusion into `N(Fin_*)` of the simplicial subset of the maps that keep every point in
place is an inner fibration between ∞-categories. -/
theorem innerFibration_fixing :
    Quasicategory (NFin.arrows FinPtd.fixing.{u} : SSet.{u}) ∧
      InnerFibration (NFin.arrows FinPtd.fixing.{u}).ι := by
  have hq : Quasicategory (NFin.arrows FinPtd.fixing.{u} : SSet.{u}) :=
    (NFin.arrows.quasicategory_iff FinPtd.fixing_id).2 FinPtd.fixing_comp
  exact ⟨hq, innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) _⟩

/-- That invertible edges lift matters. The inclusion into `N(Fin_*)` of the simplicial subset
of the maps that keep every point in place is not an isofibration: the exchange of the two
points of `⟨2⟩` is invertible and does not lift. -/
theorem not_isIsofibration_fixing : ¬ IsIsofibration (NFin.arrows FinPtd.fixing.{u}).ι :=
  fun h => FinPtd.not_fixing_swap
    ((isIsofibration_arrows_ι_iff _ FinPtd.fixing_id FinPtd.fixing_comp).1 h FinPtd.swap
      inferInstance)

/-- That the lifts be invertible matters. The nerve of the parity functor from the ordered set
of natural numbers to the free-living isomorphism is an inner fibration between ∞-categories
along which every edge lifts with a given source (`exists_lift_nerveMap_parity`), but it is not
an isofibration: the edge of the isomorphism is invertible, and the only invertible edges of the
nerve of the natural numbers have equal ends. -/
theorem not_isIsofibration_nerveMap_parity : ¬ IsIsofibration (nerveMap parity) := by
  rintro ⟨-, -, -, hl⟩
  obtain ⟨x', e, he, h⟩ := hl (ComposableArrows.mk₀ (0 : ℕ)) coherentIso.x₁
    (coherentIso.hom.ofEq (ComposableArrows.ext₀ rfl) rfl) ⟨coherentIso.invStructHom.ofEq rfl⟩
  exact not_exists_invStruct_lift_parity ⟨x', e, he, h⟩

/-! ### Fibrations of ∞-operads -/

/-- The identity of an ∞-category over `N(Fin_*)` is a fibration of ∞-operads. -/
theorem isOperadFibration_id (p : C ⟶ NFin.{u}) [Quasicategory C] :
    IsOperadFibration p p (𝟙 C) :=
  ⟨⟨Category.id_comp p, fun _ he => he⟩, isIsofibration_id⟩

/-- Fibrations of ∞-operads compose. -/
theorem IsOperadFibration.comp {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {r : E ⟶ NFin.{u}}
    {F : C ⟶ D} {G : D ⟶ E} (hF : IsOperadFibration p q F) (hG : IsOperadFibration q r G) :
    IsOperadFibration p r (F ≫ G) :=
  ⟨⟨by rw [Category.assoc, hG.1.1, hF.1.1], fun e he => hG.1.2 _ (hF.1.2 e he)⟩,
    hF.2.comp hG.2⟩

/-- A fibration of ∞-operads lies over `N(Fin_*)` and sends inert edges to inert edges. -/
theorem IsOperadFibration.isInertEdgeOver {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {F : C ⟶ D}
    (hF : IsOperadFibration p q F) {e : C _⦋1⦌} (he : IsInertEdgeOver p e) :
    F ≫ q = p ∧ IsInertEdgeOver q (F.app _ e) :=
  ⟨hF.1.1, hF.1.2 e he⟩

/-- A fibration of ∞-operads is an inner fibration between ∞-categories. -/
theorem IsOperadFibration.innerFibration {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {F : C ⟶ D}
    (hF : IsOperadFibration p q F) : Quasicategory C ∧ Quasicategory D ∧ InnerFibration F :=
  ⟨hF.2.1, hF.2.2.1, hF.2.2.2.1⟩

/-- Along a fibration of ∞-operads the lifts of invertible edges are invertible: for no maps to
`N(Fin_*)` is the nerve of the parity functor from the natural numbers to the free-living
isomorphism a fibration of ∞-operads, although every edge lifts along it
(`exists_lift_nerveMap_parity`). -/
theorem not_isOperadFibration_nerveMap_parity (p : nerve ℕ ⟶ NFin.{0})
    (q : coherentIso.{0} ⟶ NFin.{0}) : ¬ IsOperadFibration p q (nerveMap parity) :=
  fun h => not_isIsofibration_nerveMap_parity h.2

/-- The fibrations of ∞-operads onto the commutative ∞-operad are the structure maps that are
isofibrations. -/
theorem isOperadFibration_comm_iff (p F : C ⟶ NFin.{u}) :
    IsOperadFibration p (𝟙 NFin.{u}) F ↔ F = p ∧ IsIsofibration p := by
  constructor
  · intro h
    obtain rfl : F = p := (Category.comp_id F).symm.trans h.1.1
    exact ⟨rfl, h.2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨Category.comp_id _, fun e he => ⟨he.1, isCoCartesianEdge_id _⟩⟩, h⟩

/-- For a class `W` of maps that contains the identities and is closed under composition, the
simplicial subset of `W` is fibred over the commutative ∞-operad exactly when `W` contains all
isomorphisms. -/
theorem isOperadFibration_arrows_ι_iff (W : MorphismProperty FinPtd.{u})
    (hid : ∀ a : FinPtd.{u}, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)) :
    IsOperadFibration (NFin.arrows W).ι (𝟙 NFin.{u}) (NFin.arrows W).ι ↔
      ∀ {a b : FinPtd.{u}} (f : a ⟶ b), IsIso f → W f :=
  (isOperadFibration_comm_iff _ _).trans
    ((and_iff_right rfl).trans (isIsofibration_arrows_ι_iff W hid hcomp))

/-- A simplicial subset of `N(Fin_*)` cut out by a class of maps that contains the inert maps
and is closed under composition is fibred over the commutative ∞-operad: such are the ∞-operads
cut out of `N(Fin_*)` by a class of maps. -/
theorem isOperadFibration_arrows_ι (W : MorphismProperty FinPtd.{u})
    (hin : ∀ ⦃a b : FinPtd.{u}⦄ (f : a ⟶ b), FinPtd.IsInert f → W f)
    (hcomp : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)) :
    IsOperadFibration (NFin.arrows W).ι (𝟙 NFin.{u}) (NFin.arrows W).ι :=
  (isOperadFibration_arrows_ι_iff W (fun a => hin _ (FinPtd.IsInert.id a)) hcomp).2
    fun f _ => hin f (FinPtd.IsInert.of_isIso f)

/-- The inclusion of the trivial ∞-operad into the commutative ∞-operad is a fibration of
∞-operads. -/
theorem isOperadFibration_triv_comm :
    IsOperadFibration (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι (𝟙 NFin.{u})
      (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι :=
  isOperadFibration_arrows_ι _ (fun _ _ _ hf => hf) fun _ _ hf hg => hf.comp hg

/-- The trivial ∞-operad is fibred over the simplicial subset of every class `W` of maps that
contains the inert maps, is closed under composition and can be cancelled along the inert
maps. -/
theorem isOperadFibration_homOfLE_triv (W : MorphismProperty FinPtd.{u})
    (hin : ∀ ⦃a b : FinPtd.{u}⦄ (f : a ⟶ b), FinPtd.IsInert f → W f)
    (hcomp : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g))
    (hcan : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), FinPtd.IsInert f → W (f ≫ g) → W g) :
    IsOperadFibration (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι (NFin.arrows W).ι
      (Subcomplex.homOfLE (NFin.arrows.mono hin)) :=
  ⟨⟨rfl, fun e he => ⟨he.1, NFin.arrows.isCoCartesianEdge_ι (fun a => hin _ (FinPtd.IsInert.id a))
    _ fun h hh => hcan _ h ((NFin.arrows.mem_one_iff FinPtd.IsInert.id e.1).1 e.2) hh⟩⟩,
    isIsofibration_homOfLE FinPtd.IsInert.id (fun _ _ hf hg => hf.comp hg)
      (fun f _ => FinPtd.IsInert.of_isIso f) hin hcomp⟩

/-- The inclusion into `N(Fin_*)` of the simplicial subset of the maps that keep every point in
place is a map of ∞-operads to the commutative ∞-operad. -/
theorem isOperadMap_fixing :
    IsOperadMap (NFin.arrows FinPtd.fixing.{u}).ι (𝟙 NFin.{u})
      (NFin.arrows FinPtd.fixing.{u}).ι :=
  ⟨Category.comp_id _, fun _ he => ⟨he.1, isCoCartesianEdge_id _⟩⟩

/-- That a fibration is a categorical fibration matters. The inclusion into `N(Fin_*)` of the
simplicial subset of the maps that keep every point in place is a map of ∞-operads
(`isOperadMap_fixing`) and an inner fibration between ∞-categories (`innerFibration_fixing`),
but not a fibration of ∞-operads. -/
theorem not_isOperadFibration_fixing :
    ¬ IsOperadFibration (NFin.arrows FinPtd.fixing.{u}).ι (𝟙 NFin.{u})
      (NFin.arrows FinPtd.fixing.{u}).ι :=
  fun h => not_isIsofibration_fixing h.2

/-- The inclusion of the trivial ∞-operad into the simplicial subset of the inert maps together
with the maps to the base point from a set with at least one other point is an isofibration. -/
theorem isIsofibration_homOfLE_inertOrNull :
    IsIsofibration (Subcomplex.homOfLE (NFin.arrows.mono (W := fun _ _ f => FinPtd.IsInert.{u} f)
      (W' := FinPtd.inertOrNull.{u}) fun _ _ _ hf => Or.inl hf)) :=
  isIsofibration_homOfLE FinPtd.IsInert.id (fun _ _ hf hg => hf.comp hg)
    (fun f _ => FinPtd.IsInert.of_isIso f) (fun _ _ _ hf => Or.inl hf) FinPtd.inertOrNull_comp

/-- That a fibration is a map of ∞-operads matters. The isofibration
`isIsofibration_homOfLE_inertOrNull` lies over `N(Fin_*)`, but it is not a fibration of
∞-operads: the edge of the inert map `⟨1⟩ → ⟨0⟩` is inert in the trivial ∞-operad and not
coCartesian in the larger subset. -/
theorem not_isOperadFibration_homOfLE_inertOrNull :
    ¬ IsOperadFibration (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι
      (NFin.arrows FinPtd.inertOrNull.{u}).ι
      (Subcomplex.homOfLE (NFin.arrows.mono fun _ _ _ hf => Or.inl hf)) := fun h =>
  NFin.arrows.not_isCoCartesianEdge_inertOrNull _ rfl
    (h.1.2 ⟨ComposableArrows.mk₁ FinPtd.toZero.{u},
      (NFin.arrows.mem_one_iff FinPtd.IsInert.id _).2 FinPtd.isInert_toZero⟩
      ⟨(NFin.arrows.mem_one_iff FinPtd.IsInert.id _).1
        ((NFin.arrows.mem_one_iff FinPtd.IsInert.id _).2 FinPtd.isInert_toZero),
        NFin.arrows.isCoCartesianEdge_isInert _⟩).2

/-- That the target be an ∞-category matters. The inclusion of the trivial ∞-operad into the
simplicial subset of the inert maps together with the maps out of `⟨0⟩` lies over `N(Fin_*)`,
sends inert edges to inert edges and is an inner fibration along which invertible edges lift;
but it is not a fibration of ∞-operads: the larger subset is not an ∞-category, since its class
of maps is not closed under composition. -/
theorem not_isOperadFibration_homOfLE_inertOrFromZero :
    ¬ IsOperadFibration (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι
      (NFin.arrows FinPtd.inertOrFromZero.{u}).ι
      (Subcomplex.homOfLE (NFin.arrows.mono fun _ _ _ hf => Or.inl hf)) := fun h =>
  FinPtd.not_inertOrFromZero_comp
    ((NFin.arrows.quasicategory_iff fun a => Or.inl (FinPtd.IsInert.id a)).1 h.2.2.1)

/-- A map over `N(Fin_*)` that is not the structure map is not a fibration onto the commutative
∞-operad: the identity of `N(Fin_*)` is not a fibration from the constant map at `⟨0⟩`. -/
theorem not_isOperadFibration_id_const :
    ¬ IsOperadFibration (SSet.const (NFin.pt.{u} 0)) (𝟙 NFin.{u}) (𝟙 NFin.{u}) := fun h => by
  have h₁ : (𝟙 NFin.{u} : NFin.{u} ⟶ NFin.{u}) = SSet.const (NFin.pt.{u} 0) :=
    ((isOperadFibration_comm_iff _ _).1 h).1
  have h₂ : NFin.pt.{u} 1 = NFin.pt.{u} 0 :=
    congrFun (congrArg (fun φ => (φ.app (op ⦋0⦌) : NFin.{u} _⦋0⦌ → NFin.{u} _⦋0⦌)) h₁)
      (NFin.pt.{u} 1)
  have h₃ := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => (s.obj 0).card) h₂
  exact absurd h₃ (by decide)

/-! ### Agreement with the notion over the other nerve -/

/-- The notion agrees with `SSet.IsFibrationOfOperads`, which is stated over the nerve `N(Fin∗)`
of the category `CategoryTheory.FinPointed` and asks the source to be an ∞-operad: a map `F` to
a quasi-category `D` over `N(Fin_*)` is a fibration of ∞-operads in that sense exactly when its
source is an ∞-operad and it is a fibration of ∞-operads in the sense of this file. -/
theorem isFibrationOfOperads_iff [Quasicategory D] (q : D ⟶ NFin.{u}) (F : C ⟶ D) :
    SSet.IsFibrationOfOperads (q ≫ nfinIso.hom) F ↔
      InfinityCat.IsInfinityOperad (F ≫ q) ∧ IsOperadFibration (F ≫ q) q F := by
  have hop : InfinityCat.IsInfinityOperad (F ≫ q) ↔
      SSet.IsInfinityOperad (F ≫ q ≫ nfinIso.hom) := by
    have w : (Iso.refl C).hom ≫ F ≫ q ≫ nfinIso.hom = (F ≫ q) ≫ nfinIso.hom := by simp
    exact and_congr (quasicategory_iff_innerFibrations (Iso.refl C) w)
      (and_congr (inert_lift_iff (Iso.refl C) w)
        (and_congr (relative_product_iff (Iso.refl C) w) (segal_exists_iff (Iso.refl C) w)))
  have hin : ∀ {X : SSet.{u}} (r : X ⟶ NFin.{u}) (r' : X ⟶ finPointedNerve.{u})
      (_ : r' = r ≫ nfinIso.hom) (e : X _⦋1⦌), SSet.IsInertOver r' e ↔ IsInertEdgeOver r e := by
    rintro X r _ rfl e
    exact and_congr (inert_nfinIso_hom_iff (r.app _ e))
      ⟨fun h => isCoCartesianEdge_of_iso (Iso.refl X) nfinIso (Category.id_comp _) h,
        fun h => isCocartesianEdge_of_iso (Iso.refl X) nfinIso (Category.id_comp _) h⟩
  constructor
  · rintro ⟨hiso, hop', hpres, -⟩
    have hO := hop.2 hop'
    exact ⟨hO, ⟨rfl, fun e he => (hin q _ rfl _).1
      (hpres e ((hin (F ≫ q) _ (Category.assoc _ _ _).symm e).2 he))⟩,
      (isIsofibration_iff_sset F).2 ⟨hO.1, inferInstance, hiso⟩⟩
  · rintro ⟨hO, ⟨-, hpres⟩, hiso⟩
    exact ⟨((isIsofibration_iff_sset F).1 hiso).2.2, hop.1 hO, fun e he => (hin q _ rfl _).2
      (hpres e ((hin (F ≫ q) _ (Category.assoc _ _ _).symm e).1 he)), inferInstance⟩

end InfinityCat

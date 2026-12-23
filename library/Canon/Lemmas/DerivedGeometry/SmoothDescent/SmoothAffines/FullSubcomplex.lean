import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.Labelled
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Descent to full simplicial subsets that hold the initial tuples

Let `f : U ⟶ K` be a left fibration with labelled source and `P` a set of vertices of `K` over
which there are, for all labellings, strongly initial tuples of `f`.  If sections descend to the image of `f`, then they descend to
the full simplicial subset on `P` exactly when, from there, they descend to its part in the
image.  The latter follows when, under every vertex in `P`, sections descend to the image and
there are initial tuples over `P`.

## Main results

* `DerivedGeometry.descends_fullSubcomplex_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (family toBase)

namespace InfinityCat

/-- A monomorphism whose image holds every simplex with vertices in it reflects strongly initial
vertices. -/
theorem isStronglyInitial_of_mono {X' X : SSet.{u}} (t : X' ⟶ X) [Mono t]
    (ht : ∀ (n : SimplexCategoryᵒᵖ) (z : X.obj n),
      (∀ i : ⦋0⦌ ⟶ n.unop, X.map i.op z ∈ Set.range (t.app (op ⦋0⦌))) →
        z ∈ Set.range (t.app n))
    {x : X' _⦋0⦌} (hx : IsStronglyInitial (t.app _ x)) : IsStronglyInitial x := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ t) (congrArg (t.app _) hσ)
  obtain ⟨y, hy⟩ := ht (op ⦋n + 1⦌) (SSet.yonedaEquiv τ) fun i => by
    let w : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨(Δ[n + 1] : SSet.{u}).map i.op (stdSimplex.objEquiv.symm (𝟙 _)),
        (boundary_obj_eq_univ 0 (n + 1)).symm ▸ Set.mem_univ _⟩
    refine ⟨σ.app _ w, ?_⟩
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hτ _) w).symm.trans ?_)
    exact NatTrans.naturality_apply τ i.op (stdSimplex.objEquiv.symm (𝟙 _))
  have hl : SSet.yonedaEquiv.symm y ≫ t = τ := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy])
  exact ⟨SSet.yonedaEquiv.symm y, (cancel_mono t).1 (by rw [Category.assoc, hl, hτ])⟩

/-- An included strongly initial vertex is initial over the index. -/
theorem relativeContravariantNerve.isInitialOver_inclusion {I : Type u} [SmallCategory I]
    {P : Iᵒᵖ ⥤ SSet.{u}} (i : I) {z : (P.obj (op i)) _⦋0⦌} (hz : IsStronglyInitial z) :
    IsInitialOver (relativeContravariantNerve.proj P)
      ((relativeContravariantNerve.inclusion P i).app _ z) :=
  relativeContravariantNerve.isInitialOver_proj _ fun {j} h => by
    obtain rfl : i = j := h
    rw [relativeContravariantNerve.firstValue_inclusion _ _ rfl, eqToHom_refl, op_id, P.map_id]
    exact hz

namespace MarkedPair

variable {X S K K' : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

omit [Quasicategory S] in
/-- The pullback of a simplicial subset is its preimage, for descent. -/
theorem descends_toBase_ι_iff (hq : InnerFibration q) (v : K' ⟶ S) (W : K.Subcomplex)
    (g : K' ⟶ K) :
    Descends q v (toBase W.ι g) ↔ Descends q v (W.preimage g).ι := by
  have hr : ∀ (n : SimplexCategoryᵒᵖ) (w : (family W.ι g : SSet.{u}).obj n),
      w.1.2 ∈ (W.preimage g).obj n := fun n w => by
    have h : (w.1.1.1 : K.obj n) = g.app n w.1.2 := w.2
    change g.app n w.1.2 ∈ W.obj n
    exact h ▸ w.1.1.2
  let e : (family W.ι g : SSet.{u}) ⟶ (W.preimage g : SSet.{u}) :=
    Subcomplex.lift (toBase W.ι g) (by rintro n _ ⟨w, rfl⟩; exact hr n w)
  have : ∀ n, IsIso (e.app n) := fun n => (isIso_iff_bijective _).2 ⟨fun a b hab => by
      have h₂ : a.1.2 = b.1.2 := congrArg Subtype.val hab
      exact Subtype.ext (Prod.ext (Subtype.ext
        ((a.2 : _).trans ((congrArg (g.app n) h₂).trans b.2.symm))) h₂),
    fun z => ⟨⟨(⟨_, z.2⟩, z.1), rfl⟩, rfl⟩⟩
  have : IsIso e := NatIso.isIso_of_isIso_app e
  have he : e ≫ (W.preimage g).ι = toBase W.ι g := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← he] at h
    exact Descends.of_comp_right (descends_of_isIso hq e) h
  · rw [← he]
    exact h.comp (descends_of_isIso hq e)

omit [Quasicategory S] in
/-- Descent to a simplicial subset transported along an isomorphism. -/
theorem descends_preimage_ι_of_isIso (hq : InnerFibration q) {v : K ⟶ S} (e : K' ⟶ K) [IsIso e]
    (W : K.Subcomplex) (h : Descends q v W.ι) : Descends q (e ≫ v) (W.preimage e).ι := by
  let e' : (W.preimage e : SSet.{u}) ⟶ (W : SSet.{u}) :=
    Subcomplex.lift ((W.preimage e).ι ≫ e) (by rintro n _ ⟨z, rfl⟩; exact z.2)
  have : ∀ n, IsIso (e'.app n) := fun n => (isIso_iff_bijective _).2
    ⟨fun a b hab => Subtype.ext ((isIso_iff_bijective (e.app n)).1 inferInstance |>.1
      (congrArg Subtype.val hab)), fun z => by
      obtain ⟨y, hy⟩ := ((isIso_iff_bijective (e.app n)).1 inferInstance).2 z.1
      exact ⟨⟨y, show e.app n y ∈ W.obj n from hy ▸ z.2⟩, Subtype.ext hy⟩⟩
  have : IsIso e' := NatIso.isIso_of_isIso_app e'
  refine Descends.of_comp_left (descends_of_isIso hq e) ?_
  have : (W.preimage e).ι ≫ e = e' ≫ W.ι := rfl
  rw [this]
  exact h.comp (descends_of_isIso hq e')

end MarkedPair

end InfinityCat

namespace DerivedGeometry

variable {U K K' X S : SSet.{u}} {q : X ⟶ S}

/-- The image of a pulled back map is the preimage of the image. -/
theorem fullSubcomplex_imageVertices_toBase (f : U ⟶ K) (g : K' ⟶ K) :
    InfinityCat.fullSubcomplex K' (imageVertices (toBase f g)) =
      (InfinityCat.fullSubcomplex K (imageVertices f)).preimage g := by
  refine Subfunctor.ext (funext fun n => Set.ext fun z => ?_)
  change (∀ w, K'.map _ z ∈ imageVertices (toBase f g)) ↔
    ∀ w, K.map _ (g.app n z) ∈ imageVertices f
  refine forall_congr' fun w => ?_
  rw [← NatTrans.naturality_apply]
  refine ⟨fun ⟨a, ha⟩ => ⟨a.1.1, (a.2 : _).trans (congrArg (g.app _) ha)⟩,
    fun ⟨a, ha⟩ => ⟨⟨(a, K'.map w.op z), ha⟩, rfl⟩⟩

variable {I : Type u} [SmallCategory I] {e : I ⥤ SimplexCategory} {Λ : Type u}
  {c : ∀ n, U.obj n → Λ}
  (hc : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : U.obj n), c m (U.map φ x) = c n x)

/-- The labels of the source of a pullback. -/
abbrev familyLabel (c : ∀ n, U.obj n → Λ) (f : U ⟶ K) (g : K' ⟶ K) :
    ∀ n, (family f g : SSet.{u}).obj n → Λ :=
  fun n w => c n w.1.1

/-- The labelled tuples of a pullback are tuples. -/
def labelledBaseChange (f : U ⟶ K) (g : K' ⟶ K) :
    labelledTuples e (toBase f g) (familyLabel c f g) (fun φ w => hc φ w.1.1) ⟶
      labelledTuples e f c hc where
  app j :=
    { app := fun n => ↾fun p => ⟨(fibrePowerBaseChange f g (e.obj j.unop.obj)).app n p.1, p.2⟩
      naturality := fun _ _ φ => ConcreteCategory.hom_ext _ _ fun p =>
        Subtype.ext (NatTrans.naturality_apply (fibrePowerBaseChange f g _) φ p.1) }
  naturality _ _ _ := rfl

/-- A strongly initial labelled tuple over a vertex in `P` lifts to one of the pullback to the
full simplicial subset on `P`. -/
theorem exists_isStronglyInitial_lift (f : U ⟶ K) (P : Set (K _⦋0⦌)) (j : LabelledIndex e Λ)
    (x : ((labelledTuples e f c hc).obj (op j)) _⦋0⦌) (hx : IsStronglyInitial x)
    (hP : x.1.1.1 ∈ P) :
    ∃ y, ((labelledBaseChange hc f (InfinityCat.fullSubcomplex K P).ι).app (op j)).app _ y = x ∧
      IsStronglyInitial y := by
  let F := InfinityCat.fullSubcomplex K P
  let t := (labelledBaseChange (e := e) hc f F.ι).app (op j)
  have hinj : ∀ n, Function.Injective (t.app n) := fun n a b hab =>
    Subtype.ext (fibrePowerBaseChange_injective f F.ι _ n a.1 b.1 (congrArg Subtype.val hab)
      (Subtype.ext (congrArg (fun w => w.1.1.1) hab)))
  have : ∀ n, Mono (t.app n) := fun n => (mono_iff_injective _).2 (hinj n)
  have : Mono t := NatTrans.mono_of_mono_app t
  have hlift : ∀ n (z : ((labelledTuples e f c hc).obj (op j)).obj n), z.1.1.1 ∈ F.obj n →
      z ∈ Set.range (t.app n) := fun n z hb => by
    obtain ⟨a, ha, -⟩ := exists_fibrePowerBaseChange_eq f F.ι _ n z.1 ⟨z.1.1.1, hb⟩ rfl
    exact ⟨⟨a, fun b => (congrArg (fun w => c n (w.1.2 b)) ha).trans (z.2 b)⟩, Subtype.ext ha⟩
  obtain ⟨y, hy⟩ := hlift _ x ((vertex_mem_fullSubcomplex_iff _).2 hP)
  refine ⟨y, hy, isStronglyInitial_of_mono t (fun n z hz => hlift n z fun i => ?_) (hy.symm ▸ hx)⟩
  obtain ⟨a, ha⟩ := hz i
  have h : (a.1.1.1.1 : K _⦋0⦌) = K.map i.op z.1.1.1 := congrArg (fun w => w.1.1.1) ha
  exact h ▸ (vertex_mem_fullSubcomplex_iff _).1 a.1.1.1.2

variable [Quasicategory S] [Quasicategory K] {D : I ⥤ I} {η : 𝟭 I ⟶ D} {i₀ : I}
  {η₀ : (Functor.const I).obj i₀ ⟶ D} {τ : D ⋙ e ⟶ e ⋙ shiftSimplex}

/-- **Descent to a full simplicial subset holding initial tuples** is descent from it to its
part in the image. -/
theorem descends_fullSubcomplex_iff (hq : IsCoCartesianFibration q) (v : K ⟶ S) {f : U ⟶ K}
    (hf : leftFibrations f) (hi₀ : e.obj i₀ = ⦋0⦌)
    (hη : ∀ i, e.map (η.app i) ≫ τ.app i = shiftSimplexSucc.app (e.obj i))
    (hη₀ : ∀ i a, (e.map (η₀.app i) ≫ τ.app i).toOrderHom a = 0)
    (P : Set (K _⦋0⦌)) (x : ∀ j, ((labelledTuples e f c hc).obj (op j)) _⦋0⦌)
    (hx : ∀ j, IsStronglyInitial (x j)) (hP : ∀ j, (x j).1.1.1 ∈ P)
    (hW : Descends q v (InfinityCat.fullSubcomplex K (imageVertices f)).ι) :
    Descends q v (InfinityCat.fullSubcomplex K P).ι ↔
      Descends q ((InfinityCat.fullSubcomplex K P).ι ≫ v)
        ((InfinityCat.fullSubcomplex K (imageVertices f)).preimage
          (InfinityCat.fullSubcomplex K P).ι).ι := by
  let p := (InfinityCat.fullSubcomplex K P).ι
  let f' := toBase f p
  have hf' : leftFibrations f' := leftFibrations_toBase hf p
  choose y hy hyi using fun j => exists_isStronglyInitial_lift hc f P j (x j) (hx j) (hP j)
  let P' := labelledTuples e f' (familyLabel c f p) (fun φ w => hc φ w.1.1)
  let ε' := labelledTuplesImage e f' (familyLabel c f p) (fun φ w => hc φ w.1.1)
  obtain ⟨φ', hφ', hφ'v, -, -⟩ := relativeContravariantNerve.exists_section_descends
    (P := P') hq (relativeContravariantNerve.desc ε' ≫ p ≫ v) y hyi
  let m : relativeContravariantNerve P' ⟶ relativeContravariantNerve (labelledTuples e f c hc) :=
    relativeContravariantNerve.map (𝟭 _) (labelledBaseChange hc f p)
  have hφ : (φ' ≫ m) ≫ relativeContravariantNerve.proj (labelledTuples e f c hc) = 𝟙 _ := by
    rw [Category.assoc, show m ≫ relativeContravariantNerve.proj (labelledTuples e f c hc) =
      relativeContravariantNerve.proj P' from rfl, hφ']
  have hφi : ∀ a, IsInitialOver (relativeContravariantNerve.proj (labelledTuples e f c hc))
      ((φ' ≫ m).app _ a) := fun a => by
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective a
    have hv : (φ' ≫ m).app (op ⦋0⦌)
          (show (nerve (LabelledIndex e Λ)) _⦋0⦌ from nerveEquiv.symm j) =
        (relativeContravariantNerve.inclusion (labelledTuples e f c hc) j).app _ (x j) := by
      change m.app _ (φ'.app _ (show (nerve (LabelledIndex e Λ)) _⦋0⦌ from nerveEquiv.symm j)) = _
      rw [hφ'v, ← hy j]
      rfl
    rw [hv]
    exact relativeContravariantNerve.isInitialOver_inclusion j (hx j)
  have hφ'i : ∀ a, IsInitialOver (relativeContravariantNerve.proj P') (φ'.app _ a) := fun a => by
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective a
    rw [hφ'v]
    exact relativeContravariantNerve.isInitialOver_inclusion j (hyi j)
  have hd := (descends_image_iff_of_section (D := D) (η := η) (η₀ := η₀) (τ := τ) e f c hc hq v hf
    hi₀ hη hη₀ hφ hφi).1 hW
  have hd' := descends_image_iff_of_section (D := D) (η := η) (η₀ := η₀) (τ := τ) e f'
    (familyLabel c f p) (fun φ w => hc φ w.1.1) hq (p ≫ v) hf' hi₀ hη hη₀ hφ' hφ'i
  rw [fullSubcomplex_imageVertices_toBase] at hd'
  have heq : (φ' ≫ m) ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc) =
      (φ' ≫ relativeContravariantNerve.desc ε') ≫ p := by
    ext n s
    rfl
  rw [heq] at hd
  exact ⟨fun h => hd'.2 (h.of_comp_left hd),
    fun h => MarkedPair.Descends.of_comp_right (hd'.1 h) hd⟩

end DerivedGeometry

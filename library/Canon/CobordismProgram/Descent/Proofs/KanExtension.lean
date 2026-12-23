import Canon.CobordismProgram.Descent.Proofs.Extension
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence

/-!
# Extending a sharp map over a Kan complex

Repeated horn fillings extend a sharp map to a sharp map over a Kan complex, with weakly equivalent
total spaces and bases and with unchanged base changes up to weak homotopy equivalence.

## Main definitions

* `CobordismProgram.Descent.IsExtension`: an extension of a map over a larger base.

## Main results

* `CobordismProgram.Descent.IsSharp.exists_isExtension_kanComplex`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {R R' R'' B B' B'' A : SSet.{u}}

/-- An extension of a map over a larger base: both inclusions are weak homotopy equivalences, the
bases injectively, and base changes to the old base are weakly equivalent. -/
structure IsExtension {q : R ⟶ B} {q' : R' ⟶ B'} (k : R ⟶ R') (j : B ⟶ B')
    (w : k ≫ q' = q ≫ j) : Prop where
  /-- The bases are included injectively. -/
  mono : Mono j
  /-- The inclusion of bases is a weak homotopy equivalence. -/
  base : IsWeakEquivalence j
  /-- The inclusion of total spaces is a weak homotopy equivalence. -/
  total : IsWeakEquivalence k
  /-- The base changes to the old base are weakly equivalent. -/
  pair : ∀ {A : SSet.{u}} (a : A ⟶ B), IsWeakEquivalence (pairMap k j w a)

/-- Every map extends itself. -/
theorem IsExtension.id (q : R ⟶ B) :
    IsExtension (q := q) (q' := q) (𝟙 R) (𝟙 B) (by rw [Category.id_comp, Category.comp_id]) where
  mono := inferInstance
  base := isWeakEquivalence_id B
  total := isWeakEquivalence_id R
  pair _ := isWeakEquivalence_of_bijective _ fun _ ↦
    ⟨fun _ _ e ↦ Subtype.ext (congrArg Subtype.val e :),
      fun ⟨⟨x, t⟩, hx⟩ ↦ ⟨⟨(x, t), hx⟩, rfl⟩⟩

/-- An extension of an extension is an extension. -/
theorem IsExtension.comp {q : R ⟶ B} {q' : R' ⟶ B'} {q'' : R'' ⟶ B''} {k : R ⟶ R'} {j : B ⟶ B'}
    {w : k ≫ q' = q ≫ j} {k' : R' ⟶ R''} {j' : B' ⟶ B''} {w' : k' ≫ q'' = q' ≫ j'}
    (h : IsExtension k j w) (h' : IsExtension k' j' w') :
    IsExtension (k ≫ k') (j ≫ j')
      (show (k ≫ k') ≫ q'' = q ≫ j ≫ j' by rw [Category.assoc, w', reassoc_of% w]) where
  mono := have := h.mono; have := h'.mono; mono_comp j j'
  base := h.base.comp h'.base
  total := h.total.comp h'.total
  pair {A} a := by
    have hr : IsWeakEquivalence
        (reindex (a' := (a ≫ j) ≫ j') (a := a ≫ j ≫ j') (𝟙 A) (by simp) q'') :=
      isWeakEquivalence_of_bijective _ fun _ ↦
        ⟨fun _ _ e ↦ Subtype.ext (congrArg Subtype.val e :),
          fun ⟨⟨x, t⟩, hx⟩ ↦ ⟨⟨(x, t), hx⟩, rfl⟩⟩
    convert (h.pair a).comp ((h'.pair (a ≫ j)).comp hr) using 1
    ext l z
    rfl

section Colimit

variable (F : ℕ ⥤ SSet.{u}) {c : Cocone F} (hc : IsColimit c) (N : ℕ)

include hc in
/-- A stage of a sequence includes into the colimit by a weak homotopy equivalence when the later
maps of the sequence are weak homotopy equivalences. -/
theorem isWeakEquivalence_ι_app
    (h : ∀ k (hk : N ≤ k), IsWeakEquivalence (F.map (homOfLE hk))) :
    IsWeakEquivalence (c.ι.app N) := by
  let m : ℕ ⥤ ℕ :=
    (show Monotone fun k ↦ min k N from fun a b hab ↦ min_le_min hab le_rfl).functor
  let f : m ⋙ F ⟶ F :=
    { app := fun k ↦ F.map (homOfLE (min_le_left k N))
      naturality := fun a b u ↦ by
        change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
        rw [← F.map_comp, ← F.map_comp]
        rfl }
  let d : Cocone (m ⋙ F) :=
    { pt := F.obj N
      ι :=
        { app := fun k ↦ F.map (homOfLE (min_le_right k N))
          naturality := fun a b u ↦ by
            change F.map _ ≫ F.map _ = F.map _ ≫ 𝟙 _
            rw [Category.comp_id, ← F.map_comp]
            rfl } }
  have htrans : ∀ {p q r : ℕ} (h₁ : p ≤ q) (h₂ : q ≤ r) {W : SSet.{u}} (g : F.obj r ⟶ W),
      F.map (homOfLE h₁) ≫ F.map (homOfLE h₂) ≫ g = F.map (homOfLE (h₁.trans h₂)) ≫ g :=
    fun h₁ h₂ W g ↦ by rw [← F.map_comp_assoc]; rfl
  have hself : ∀ {p : ℕ} (h : p ≤ p) {W : SSet.{u}} (g : F.obj p ⟶ W),
      F.map (homOfLE h) ≫ g = g := fun h W g ↦ by
    rw [show homOfLE h = 𝟙 _ from rfl, F.map_id, Category.id_comp]
  have hd : IsColimit d :=
    { desc := fun s ↦ F.map (homOfLE (le_min le_rfl le_rfl : N ≤ min N N)) ≫ s.ι.app N
      fac := fun s k ↦ by
        refine (htrans (min_le_right k N) (le_min le_rfl le_rfl) _).trans ?_
        rcases le_total k N with hk | hk
        · exact s.w (homOfLE hk)
        · rw [← s.w (homOfLE hk)]
          exact (htrans (r := min k N) _ (min_le_min hk le_rfl) _).trans (hself _ _)
      uniq := fun s g hg ↦ by
        rw [← hg N]
        exact ((htrans (r := N) (le_min le_rfl le_rfl) (min_le_right N N) g).trans
          (hself _ g)).symm }
  refine isWeakEquivalence_of_isColimit f (fun k ↦ ?_) hd hc (c.ι.app N) fun k ↦ ?_
  · have key : ∀ (p : ℕ) (hp : p ≤ k), p = k ∨ p = N → IsWeakEquivalence (F.map (homOfLE hp)) := by
      rintro p hp (rfl | rfl)
      · rw [show homOfLE hp = 𝟙 p from rfl, F.map_id]
        exact isWeakEquivalence_id _
      · exact h k hp
    exact key _ _ (min_choice k N)
  · exact (c.w _).trans (c.w _).symm

variable {F} {B : SSet.{u}} (π : c.pt ⟶ B) {A : SSet.{u}} (a : A ⟶ B)

include hc in
/-- A stage of a sequence over a base includes into the colimit by a weak homotopy equivalence
after a base change when the later maps do. -/
theorem isWeakEquivalence_map_ι_app
    (h : ∀ k (hk : N ≤ k), IsWeakEquivalence (baseChange.map a (π := c.ι.app N ≫ π)
      (π' := c.ι.app k ≫ π) (F.map (homOfLE hk)) (c.w_assoc _ _))) :
    IsWeakEquivalence (baseChange.map a (π := c.ι.app N ≫ π) (π' := π) (c.ι.app N) rfl) := by
  let Z : ℕ ⥤ SSet.{u} :=
    { obj := fun k ↦ baseChange.complex a (c.ι.app k ≫ π)
      map := fun {p k} u ↦ baseChange.map a (F.map u) (c.w_assoc u π)
      map_id := fun k ↦ by
        ext l z
        refine Subtype.ext (Prod.ext ?_ rfl)
        change (F.map (𝟙 k)).app l z.1.1 = z.1.1
        rw [F.map_id]
        rfl
      map_comp := fun u v ↦ by
        ext l z
        refine Subtype.ext (Prod.ext ?_ rfl)
        change (F.map (u ≫ v)).app l z.1.1 = (F.map v).app l ((F.map u).app l z.1.1)
        rw [F.map_comp]
        rfl }
  let d : Cocone Z :=
    { pt := baseChange.complex a π
      ι :=
        { app := fun k ↦ baseChange.map a (c.ι.app k) rfl
          naturality := fun p k u ↦ by
            ext l z
            refine Subtype.ext (Prod.ext ?_ rfl)
            change (c.ι.app k).app l ((F.map u).app l z.1.1) = (c.ι.app p).app l z.1.1
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (c.w u) l) _ } }
  refine isWeakEquivalence_ι_app Z (c := d)
    (evaluationJointlyReflectsColimits _ fun l ↦ Types.FilteredColimit.isColimitOf' _ _ ?_ ?_) N h
  · rintro ⟨⟨x, t⟩, hx⟩
    obtain ⟨k, y, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj l) hc) x
    exact ⟨k, ⟨(y, t), hx⟩, rfl⟩
  · rintro k ⟨⟨y, t⟩, hy⟩ ⟨⟨y', t'⟩, hy'⟩ e
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e)
    obtain ⟨r, u, v, huv⟩ := (Types.FilteredColimit.isColimit_eq_iff _
      (isColimitOfPreserves ((evaluation _ _).obj l) hc)).1 e₁
    obtain rfl : u = v := Subsingleton.elim _ _
    exact ⟨r, u, Subtype.ext (Prod.ext huv rfl)⟩

end Colimit

/-- **A sharp map extends over a Kan complex**, with weakly equivalent total spaces and bases and
with unchanged base changes up to weak homotopy equivalence. -/
theorem IsSharp.exists_isExtension_kanComplex {q : R ⟶ B} (hq : IsSharp q) :
    ∃ (K R' : SSet.{u}) (j : B ⟶ K) (k : R ⟶ R') (q' : R' ⟶ K) (w : k ≫ q' = q ≫ j),
      SSet.KanComplex K ∧ IsSharp q' ∧ IsExtension k j w := by
  let Stage : Type (u + 1) := { S : Σ (B R : SSet.{u}), R ⟶ B // IsSharp S.2.2 }
  choose Bn Rn jn kn qn wn hmono hsharp hj hk hp hfill using
    fun (m : ℕ) (S : Stage) ↦ S.2.exists_extension_step
      (n := m.unpair.2.unpair.1) ⟨m.unpair.2.unpair.2 % (m.unpair.2.unpair.1 + 2),
        Nat.mod_lt _ (Nat.succ_pos _)⟩
  let stage : ℕ → Stage := fun m ↦ Nat.rec ⟨⟨B, R, q⟩, hq⟩
    (fun m S ↦ ⟨⟨Bn m S, Rn m S, qn m S⟩, hsharp m S⟩) m
  let F : ℕ ⥤ SSet.{u} :=
    Functor.ofSequence (X := fun m ↦ (stage m).1.2.1) fun m ↦ kn m (stage m)
  let G : ℕ ⥤ SSet.{u} :=
    Functor.ofSequence (X := fun m ↦ (stage m).1.1) fun m ↦ jn m (stage m)
  let p : F ⟶ G := NatTrans.ofSequence (fun m ↦ (stage m).1.2.2) fun m ↦ by
    simp only [F, G, Functor.ofSequence_map_homOfLE_succ]
    exact wn m (stage m)
  have hext : ∀ N m (h : N ≤ m),
      IsExtension (F.map (homOfLE h)) (G.map (homOfLE h)) (p.naturality _) := by
    have hcongr : ∀ {R R' B B' : SSet.{u}} {q : R ⟶ B} {q' : R' ⟶ B'} {k k' : R ⟶ R'}
        {j j' : B ⟶ B'} {w : k ≫ q' = q ≫ j} {w' : k' ≫ q' = q ≫ j'} (_ : IsExtension k j w),
        k = k' → j = j' → IsExtension k' j' w' := by
      rintro R R' B B' q q' k k' j j' w w' h rfl rfl
      exact h
    intro N m h
    induction m, h using Nat.le_induction with
    | base => exact hcongr (IsExtension.id (p.app N)) (F.map_id N).symm (G.map_id N).symm
    | succ m hNm ih =>
      refine hcongr (ih.comp (w' := wn m (stage m))
        ⟨hmono m (stage m), hj m (stage m), hk m (stage m), hp m (stage m)⟩) ?_ ?_
      · refine (congrArg (F.map (homOfLE hNm) ≫ ·) (Functor.ofSequence_map_homOfLE_succ
          (X := fun m ↦ (stage m).1.2.1) (fun m ↦ kn m (stage m)) m)).symm.trans ?_
        exact (F.map_comp _ _).symm
      · refine (congrArg (G.map (homOfLE hNm) ≫ ·) (Functor.ofSequence_map_homOfLE_succ
          (X := fun m ↦ (stage m).1.1) (fun m ↦ jn m (stage m)) m)).symm.trans ?_
        exact (G.map_comp _ _).symm
  let K := colimit G
  let R' := colimit F
  let q' : R' ⟶ K := colimMap p
  have w : ∀ N, colimit.ι F N ≫ q' = p.app N ≫ colimit.ι G N := fun N ↦ ι_colimMap p N
  have hmonoι : ∀ N l, Function.Injective ((colimit.ι G N).app l) := fun N l y y' e ↦ by
    obtain ⟨r, u, v, huv⟩ := (Types.FilteredColimit.isColimit_eq_iff _
      (isColimitOfPreserves ((evaluation _ _).obj l) (colimit.isColimit G))).1 e
    obtain rfl : u = v := Subsingleton.elim _ _
    have : Mono (G.map u) := (hext N r (leOfHom u)).mono
    have : Mono ((G.map u).app l) := inferInstanceAs (Mono (((evaluation _ _).obj l).map (G.map u)))
    exact (mono_iff_injective ((G.map u).app l)).1 this huv
  have hN : ∀ N, IsExtension (colimit.ι F N) (colimit.ι G N) (w N) := fun N ↦
    { mono :=
        have : ∀ l, Mono ((colimit.ι G N).app l) := fun l ↦ (mono_iff_injective _).2 (hmonoι N l)
        NatTrans.mono_of_mono_app _
      base := isWeakEquivalence_ι_app G (colimit.isColimit G) N fun m h ↦ (hext N m h).base
      total := isWeakEquivalence_ι_app F (colimit.isColimit F) N fun m h ↦ (hext N m h).total
      pair := fun {A} a ↦ by
        let β : ∀ m (b : A ⟶ G.obj m) (_ : b ≫ colimit.ι G m = a ≫ colimit.ι G N),
            (baseChange.complex b (p.app m) : SSet.{u}) ⟶
              baseChange.complex (a ≫ colimit.ι G N) (colimit.ι F m ≫ q') := fun m b e ↦
          SSet.Subcomplex.lift (baseChange.complex b (p.app m)).ι (by
            rintro l - ⟨⟨⟨x, t⟩, hx⟩, rfl⟩
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app (w m) l) x).trans
              ((congrArg ((colimit.ι G m).app l) hx).trans
                (ConcreteCategory.congr_hom (NatTrans.congr_app e l) t)))
        have hβ : ∀ m b e, IsWeakEquivalence (β m b e) := fun m b e ↦
          isWeakEquivalence_of_bijective _ fun l ↦ by
            refine ⟨fun z z' hz ↦ ?_, ?_⟩
            · have hz' := congrArg Subtype.val hz
              exact Subtype.ext hz'
            · rintro ⟨⟨x, t⟩, hx⟩
              exact ⟨⟨(x, t), hmonoι m l ((ConcreteCategory.congr_hom (NatTrans.congr_app (w m) l)
                x).symm.trans (hx.trans
                  (ConcreteCategory.congr_hom (NatTrans.congr_app e l) t).symm))⟩, rfl⟩
        rw [show pairMap (colimit.ι F N) (colimit.ι G N) (w N) a = β N a rfl ≫
          baseChange.map (a ≫ colimit.ι G N) (colimit.ι F N) rfl from rfl]
        refine (hβ N a rfl).comp (isWeakEquivalence_map_ι_app (colimit.isColimit F) N q' _ ?_)
        intro m h
        have e : (a ≫ G.map (homOfLE h)) ≫ colimit.ι G m = a ≫ colimit.ι G N := by
          rw [Category.assoc, colimit.w]
        exact (hβ N a rfl).of_comp_left (show IsWeakEquivalence
          (pairMap _ _ (p.naturality (homOfLE h)) a ≫ β m _ e) from
            ((hext N m h).pair a).comp (hβ m _ e)) }
  refine ⟨K, R', colimit.ι G 0, colimit.ι F 0, q', w 0, ?_, fun m σ v ↦ ?_, hN 0⟩
  · -- a horn of the colimit lies in a stage and is filled in a later one
    refine (isFibrant_iff _).2 ((fibration_iff _).2 ?_)
    intro X Y f hf
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    refine ⟨fun {top _} _ ↦ ?_⟩
    have h₀ (X : SSet.{u}) [X.Finite] :
        PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)) :=
      preservesFilteredColimitsOfSize_shrink _
    have := h₀ ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u})
    obtain ⟨N, (σ : _ ⟶ G.obj N), (hσ : σ ≫ colimit.ι G N = top)⟩ :=
      Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves (coyoneda.obj
          (op ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u})))
            (colimit.isColimit G)) top
    let m := Nat.pair N (Nat.pair n i)
    have hNm : N ≤ m := Nat.left_le_pair _ _
    have key : ∀ (n' : ℕ) (i' : Fin (n' + 2)), n' = n → (i' : ℕ) = i →
        (∀ σ' : ((Λ[n' + 1, i'] : (Δ[n' + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ G.obj m,
          ∃ τ : Δ[n' + 1] ⟶ G.obj (m + 1), Λ[n' + 1, i'].ι ≫ τ = σ' ≫ jn m (stage m)) →
        ∃ τ : Δ[n + 1] ⟶ G.obj (m + 1),
          Λ[n + 1, i].ι ≫ τ = (σ ≫ G.map (homOfLE hNm)) ≫ jn m (stage m) := by
      rintro n' i' rfl hi fill
      obtain rfl := Fin.ext hi
      exact fill _
    obtain ⟨τ, hτ⟩ := key m.unpair.2.unpair.1 _ (by simp [m]) (by
      simp only [m, Nat.unpair_pair]
      exact Nat.mod_eq_of_lt i.isLt) (hfill m (stage m))
    refine ⟨⟨{ l := τ ≫ colimit.ι G (m + 1), fac_left := ?_, fac_right := terminal.hom_ext _ _ }⟩⟩
    rw [reassoc_of% hτ, ← hσ, ← colimit.w G (homOfLE hNm),
      ← colimit.w G (homOfLE m.le_succ)]
    simp only [G, Functor.ofSequence_map_homOfLE_succ]
    rfl
  · obtain ⟨N, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj (op ⦋m⦌)) (colimit.isColimit G))
      (SSet.yonedaEquiv σ)
    obtain rfl : σ = SSet.yonedaEquiv.symm y ≫ colimit.ι G N :=
      SSet.yonedaEquiv.injective (hy.symm.trans (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl))
    exact isWeakEquivalence_reindex_of_pairMap (w N) v rfl ((stage N).2 _ v) (hN N).pair

end CobordismProgram.Descent

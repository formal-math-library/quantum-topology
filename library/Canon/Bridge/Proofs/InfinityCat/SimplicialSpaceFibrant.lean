import Canon.Bridge.Proofs.InfinityCat.LatchingPart
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Lifting

/-!
# Injectively fibrant simplicial spaces

A simplicial space with a Kan space of points is injectively fibrant as soon as a map into each
later space extends along every trivial cofibration with prescribed faces: a map out of a
simplicial space is extended one degree at a time, and in each degree it is given on the latching
part.

## Main results

* `Canon.isInjectivelyFibrant_of_boundary_lifting`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Canon

variable {A B X : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- The values prescribed in degree `m + 1` on the latching part, by `u` on `A` and by `v` on
degeneracies. -/
def IsLatchingValue (i : A ⟶ B) (u : A ⟶ X) {m : ℕ} (v : B.obj (op ⦋m⦌) ⟶ X.obj (op ⦋m⦌))
    {l : SimplexCategoryᵒᵖ} (b : (B.obj (op ⦋m + 1⦌)).obj l) (y : (X.obj (op ⦋m + 1⦌)).obj l) :
    Prop :=
  (∃ x, (i.app _).app l x = b ∧ y = (u.app _).app l x) ∨
    ∃ q c, (B.map (SimplexCategory.σ q).op).app l c = b ∧
      y = (X.map (SimplexCategory.σ q).op).app l (v.app l c)

private theorem map_map_app (C : SimplexCategoryᵒᵖ ⥤ SSet.{u}) {a b c : SimplexCategory}
    (θ : a ⟶ b) (η : b ⟶ c) {l : SimplexCategoryᵒᵖ} (z : (C.obj (op c)).obj l) :
    (C.map θ.op).app l ((C.map η.op).app l z) = (C.map (θ ≫ η).op).app l z :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_comp η.op θ.op) l) z).symm

private theorem map_id_app (C : SimplexCategoryᵒᵖ ⥤ SSet.{u}) {a : SimplexCategory}
    {l : SimplexCategoryᵒᵖ} (z : (C.obj (op a)).obj l) : (C.map (𝟙 a).op).app l z = z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_id (op a)) l) z

private theorem app_map_app {C D : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (F : C ⟶ D)
    {a b : SimplexCategory} (θ : a ⟶ b) {l : SimplexCategoryᵒᵖ} (z : (C.obj (op b)).obj l) :
    (F.app (op a)).app l ((C.map θ.op).app l z) = (D.map θ.op).app l ((F.app (op b)).app l z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality θ.op) l) z

variable {i : A ⟶ B} {u : A ⟶ X} {m : ℕ} {v : B.obj (op ⦋m⦌) ⟶ X.obj (op ⦋m⦌)}

/-- A value at a degeneracy agrees with the one on `A`. -/
private theorem IsLatchingValue.eq_of_degenerate [∀ a, Mono (i.app a)]
    (hfit : i.app (op ⦋m⦌) ≫ v = u.app (op ⦋m⦌)) {l : SimplexCategoryᵒᵖ}
    {x : (A.obj (op ⦋m + 1⦌)).obj l} {q : Fin (m + 1)} {c : (B.obj (op ⦋m⦌)).obj l}
    (h : (B.map (SimplexCategory.σ q).op).app l c = (i.app _).app l x) :
    (X.map (SimplexCategory.σ q).op).app l (v.app l c) = (u.app _).app l x := by
  have hc : (i.app _).app l ((A.map (SimplexCategory.δ q.castSucc).op).app l x) = c := by
    rw [app_map_app, ← h, map_map_app, SimplexCategory.δ_comp_σ_self, map_id_app]
  have hx : (A.map (SimplexCategory.σ q).op).app l
      ((A.map (SimplexCategory.δ q.castSucc).op).app l x) = x :=
    (mono_iff_injective ((i.app _).app l)).1 inferInstance (by rw [app_map_app, hc, h])
  conv_rhs => rw [← hx, app_map_app]
  refine congrArg _ ?_
  rw [← hc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hfit l) _

/-- A prescribed value is unique. -/
theorem IsLatchingValue.unique [∀ a, Mono (i.app a)]
    (hfit : i.app (op ⦋m⦌) ≫ v = u.app (op ⦋m⦌))
    (hend : ∀ e : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌, B.map e.op ≫ v = v ≫ X.map e.op)
    {l : SimplexCategoryᵒᵖ} {b : (B.obj (op ⦋m + 1⦌)).obj l}
    {y y' : (X.obj (op ⦋m + 1⦌)).obj l} (h : IsLatchingValue i u v b y)
    (h' : IsLatchingValue i u v b y') : y = y' := by
  have hv : ∀ (e : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌) c,
      v.app l ((B.map e.op).app l c) = (X.map e.op).app l (v.app l c) := fun e c ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hend e) l) c
  rcases h with ⟨x, rfl, rfl⟩ | ⟨q, c, rfl, rfl⟩ <;>
    rcases h' with ⟨x', hx, rfl⟩ | ⟨q', c', hc, rfl⟩
  · rw [(mono_iff_injective ((i.app _).app l)).1 inferInstance hx]
  · exact (eq_of_degenerate hfit hc).symm
  · exact eq_of_degenerate hfit hx.symm
  · rcases eq_or_ne q' q with rfl | hq
    · have h := congrArg ((B.map (SimplexCategory.δ q'.castSucc).op).app l) hc
      rw [map_map_app, map_map_app, SimplexCategory.δ_comp_σ_self, map_id_app, map_id_app] at h
      rw [h]
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
      cases m with
      | zero => exact p.elim0
      | succ m =>
        obtain ⟨r, hr, θ, hθ⟩ := exists_δ_comp_σ q p
        obtain ⟨η, hη⟩ := exists_σ_comp q p
        -- `c` is degenerate along `p`
        have hcp : (B.map (SimplexCategory.σ p ≫ SimplexCategory.δ p.castSucc).op).app l c = c := by
          have hcθ : c = (B.map (SimplexCategory.σ p).op).app l ((B.map θ.op).app l c') := by
            rw [map_map_app, ← hθ, ← map_map_app, hc, map_map_app, hr, map_id_app]
          rw [hcθ, map_map_app, Category.assoc, SimplexCategory.δ_comp_σ_self, Category.comp_id]
        have hc' : (B.map (SimplexCategory.δ (q.succAbove p).castSucc ≫
            SimplexCategory.σ q).op).app l c = c' := by
          rw [← map_map_app, ← hc, map_map_app, SimplexCategory.δ_comp_σ_self, map_id_app]
        have hvc : v.app l c =
            (X.map (SimplexCategory.σ p ≫ SimplexCategory.δ p.castSucc).op).app l (v.app l c) := by
          rw [← hv, hcp]
        rw [← hc', hv, map_map_app, hvc, map_map_app, map_map_app]
        refine congrArg (fun e : (⦋m + 1 + 1⦌ : SimplexCategory) ⟶ ⦋m + 1⦌ ↦
          (X.map e.op).app l (v.app l c)) ?_
        simp only [Category.assoc]
        rw [reassoc_of% hη, SimplexCategory.δ_comp_σ_self_assoc]

/-- The prescribed values are simplicial. -/
theorem IsLatchingValue.map {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l') {b y}
    (h : IsLatchingValue i u v b y) :
    IsLatchingValue i u v ((B.obj (op ⦋m + 1⦌)).map g b) ((X.obj (op ⦋m + 1⦌)).map g y) := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨q, c, rfl, rfl⟩
  · exact Or.inl ⟨(A.obj _).map g x, NatTrans.naturality_apply (i.app _) g x,
      (NatTrans.naturality_apply (u.app _) g x).symm⟩
  · refine Or.inr ⟨q, (B.obj _).map g c,
      NatTrans.naturality_apply (B.map (SimplexCategory.σ q).op) g c, ?_⟩
    exact (NatTrans.naturality_apply _ g _).symm.trans
      (congrArg _ (NatTrans.naturality_apply v g c).symm)

/-- An extension in one degree, natural in the endomorphisms of that degree, gives one in the next
degree, compatible with faces and degeneracies. -/
theorem exists_extension_succ [∀ a, Mono (i.app a)] (hi : ∀ a, IsWeakEquivalence (i.app a))
    (hfit : i.app (op ⦋m⦌) ≫ v = u.app (op ⦋m⦌))
    (hend : ∀ e : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌, B.map e.op ≫ v = v ≫ X.map e.op)
    (hX : ∀ {U : SSet.{u}} (L : U.Subcomplex), IsWeakEquivalence L.ι →
      ∀ (t : (L : SSet) ⟶ X.obj (op ⦋m + 1⦌)) (f : Fin (m + 2) → (U ⟶ X.obj (op ⦋m⦌))),
        (∀ p p' (e e' : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌),
          e ≫ SimplexCategory.δ p = e' ≫ SimplexCategory.δ p' →
            f p ≫ X.map e.op = f p' ≫ X.map e'.op) →
        (∀ p, t ≫ X.map (SimplexCategory.δ p).op = L.ι ≫ f p) →
        ∃ t', L.ι ≫ t' = t ∧ ∀ p, t' ≫ X.map (SimplexCategory.δ p).op = f p) :
    ∃ v' : B.obj (op ⦋m + 1⦌) ⟶ X.obj (op ⦋m + 1⦌),
      i.app (op ⦋m + 1⦌) ≫ v' = u.app (op ⦋m + 1⦌) ∧
      (∀ p, B.map (SimplexCategory.δ p).op ≫ v = v' ≫ X.map (SimplexCategory.δ p).op) ∧
      ∀ q, B.map (SimplexCategory.σ q).op ≫ v' = v ≫ X.map (SimplexCategory.σ q).op := by
  classical
  let L := HigherCat.Bridge.latchingPart i (m + 1) Finset.univ
  have hmem : ∀ {l} (z : (B.obj (op ⦋m + 1⦌)).obj l), z ∈ L.obj l →
      ∃ y, IsLatchingValue i u v z y := fun {l} z hz ↦ by
    rcases (HigherCat.Bridge.mem_latchingPart_iff i _ z).1 hz with ⟨x, hx⟩ | ⟨q, -, c, hc⟩
    · exact ⟨_, Or.inl ⟨x, hx, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨q, c, hc, rfl⟩⟩
  have val_eq : ∀ {l} (z : (L : SSet).obj l) {y}, IsLatchingValue i u v z.1 y →
      (hmem z.1 z.2).choose = y := fun z _ h ↦
    IsLatchingValue.unique hfit hend (hmem z.1 z.2).choose_spec h
  let t : (L : SSet) ⟶ X.obj (op ⦋m + 1⦌) :=
    { app := fun l ↦ ↾fun z ↦ (hmem z.1 z.2).choose
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun (z : (L : SSet).obj l) ↦
        val_eq ((L : SSet).map g z) ((hmem z.1 z.2).choose_spec.map g :) }
  obtain ⟨v', hv', hface⟩ := hX L (HigherCat.Bridge.isWeakEquivalence_latchingPart i hi _ _) t
    (fun p ↦ B.map (SimplexCategory.δ p).op ≫ v)
    (fun p p' e e' h ↦ by
      rw [Category.assoc, Category.assoc, ← hend, ← hend, ← B.map_comp_assoc, ← B.map_comp_assoc,
        ← op_comp, ← op_comp, h])
    (fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      change (X.map _).app l (hmem z.1 z.2).choose = v.app l ((B.map _).app l z.1)
      rcases (hmem z.1 z.2).choose_spec with ⟨x, hx, hy⟩ | ⟨q, c, hc, hy⟩
      · rw [hy, ← hx, ← app_map_app, ← app_map_app]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfit l) _).symm
      · rw [hy, ← hc, map_map_app, map_map_app]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hend _) l) c).symm)
  refine ⟨v', SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_,
    fun p ↦ (hface p).symm, fun q ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_⟩
  · let z : (L : SSet).obj l := ⟨(i.app _).app l x,
      (HigherCat.Bridge.mem_latchingPart_iff i _ _).2 (Or.inl ⟨x, rfl⟩)⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hv' l) z).trans
      (val_eq z (Or.inl ⟨x, rfl, rfl⟩))
  · let z : (L : SSet).obj l := ⟨(B.map (SimplexCategory.σ q).op).app l c,
      (HigherCat.Bridge.mem_latchingPart_iff i _ _).2 (Or.inr ⟨q, Finset.mem_univ _, c, rfl⟩)⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hv' l) z).trans
      (val_eq z (Or.inr ⟨q, c, rfl, rfl⟩))

/-- A simplicial space with Kan points, all of whose later spaces receive extensions along trivial
cofibrations with prescribed faces, is injectively fibrant. -/
theorem isInjectivelyFibrant_of_boundary_lifting [SSet.KanComplex (X.obj (op ⦋0⦌))]
    (hX : ∀ (m : ℕ) {U : SSet.{u}} (L : U.Subcomplex), IsWeakEquivalence L.ι →
      ∀ (t : (L : SSet) ⟶ X.obj (op ⦋m + 1⦌)) (f : Fin (m + 2) → (U ⟶ X.obj (op ⦋m⦌))),
        (∀ p p' (e e' : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌),
          e ≫ SimplexCategory.δ p = e' ≫ SimplexCategory.δ p' →
            f p ≫ X.map e.op = f p' ≫ X.map e'.op) →
        (∀ p, t ≫ X.map (SimplexCategory.δ p).op = L.ι ≫ f p) →
        ∃ t', L.ι ≫ t' = t ∧ ∀ p, t' ≫ X.map (SimplexCategory.δ p).op = f p) :
    IsInjectivelyFibrant X := by
  intro A B i hi hw u
  have : ∀ a, Mono (i.app a) := fun a ↦ inferInstance
  let Good : ∀ m : ℕ, (B.obj (op ⦋m⦌) ⟶ X.obj (op ⦋m⦌)) → Prop := fun m v ↦
    i.app (op ⦋m⦌) ≫ v = u.app (op ⦋m⦌) ∧
      ∀ e : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌, B.map e.op ≫ v = v ≫ X.map e.op
  have hstep : ∀ m v, Good m v → ∃ v', Good (m + 1) v' ∧
      (∀ p, B.map (SimplexCategory.δ p).op ≫ v = v' ≫ X.map (SimplexCategory.δ p).op) ∧
      ∀ q, B.map (SimplexCategory.σ q).op ≫ v' = v ≫ X.map (SimplexCategory.σ q).op :=
    fun m v hv ↦ by
    obtain ⟨v', h₁, h₂, h₃⟩ := exists_extension_succ hw hv.1 hv.2 (hX m)
    refine ⟨v', ⟨h₁, fun e ↦ ?_⟩, h₂, h₃⟩
    by_cases he : Function.Injective e.toOrderHom
    · have : Mono e := SimplexCategory.mono_iff_injective.2 he
      rw [SimplexCategory.eq_id_of_mono e, op_id, B.map_id, X.map_id, Category.id_comp,
        Category.comp_id]
    · obtain ⟨q, θ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective e he
      obtain ⟨p, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ fun hθ ↦ by
        have := Fintype.card_le_of_surjective _ hθ
        simp at this
      simp only [op_comp, Functor.map_comp, Category.assoc, h₃, reassoc_of% hv.2 θ',
        reassoc_of% h₂]
  obtain ⟨v₀, hv₀⟩ := exists_extension_of_isWeakEquivalence (i.app (op ⦋0⦌)) (hw _) (u.app _)
  have hg₀ : Good 0 v₀ := ⟨hv₀, fun e ↦ by
    rw [show e = 𝟙 _ from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _)), op_id, B.map_id, X.map_id, Category.id_comp,
      Category.comp_id]⟩
  let F : ∀ m : ℕ, {v // Good m v} := fun m ↦
    Nat.rec ⟨v₀, hg₀⟩ (fun m v ↦ ⟨_, (hstep m v.1 v.2).choose_spec.1⟩) m
  have hF : ∀ {b c : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋c⦌),
      B.map θ.op ≫ (F b).1 = (F c).1 ≫ X.map θ.op := by
    suffices h : ∀ (s b c : ℕ), b + c = s → ∀ θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋c⦌,
        B.map θ.op ≫ (F b).1 = (F c).1 ≫ X.map θ.op from fun {b c} θ ↦ h _ b c rfl θ
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro b c hs θ
      by_cases hsurj : Function.Surjective θ.toOrderHom
      · by_cases hinj : Function.Injective θ.toOrderHom
        · obtain rfl : b = c := by simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
          exact (F b).2.2 θ
        · cases b with
          | zero => exact (hinj (fun x y _ ↦ Subsingleton.elim (α := Fin 1) x y)).elim
          | succ b =>
            obtain ⟨q, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hinj
            simp only [op_comp, Functor.map_comp, Category.assoc]
            erw [(hstep b (F b).1 (F b).2).choose_spec.2.2 q, reassoc_of% ih (b + c) (by omega) b c
              rfl θ']
      · cases c with
        | zero => exact (hsurj fun x ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
        | succ c =>
          obtain ⟨p, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hsurj
          simp only [op_comp, Functor.map_comp, Category.assoc]
          rw [ih (b + c) (by omega) b c rfl θ']
          erw [reassoc_of% (hstep c (F c).1 (F c).2).choose_spec.2.1 p]
  exact ⟨{ app := fun a ↦ (F a.unop.len).1
           naturality := fun _ _ θ ↦ hF θ.unop },
    NatTrans.ext (funext fun a ↦ (F a.unop.len).2.1)⟩

end Canon

import Canon.Lemmas.ClassicalLanglands.SixOperations.AffineDirectImage
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Sheaves whose sections split over coprime basic opens

For `g : X ⟶ Y`, an abelian sheaf `F` on `X` splits on affines over `g` if, for coprime functions
`a`, `b` on an affine open inside the preimage of an affine open, every section over `D(a) ⊓ D(b)`
is a difference of sections over `D(a)` and over `D(b)`; for `g = 𝟙 X` this is every affine open.
Quasi-coherent modules do, and so do their extensions and exhaustive unions, also when the
`O`-module structures do not glue, as for the pushforward of a D-module along a closed immersion.
If the first term of a short exact sequence splits, then sections of the last term over affine
opens lift. So these sheaves are adapted to direct image along affine morphisms.

## Main results

* `ClassicalLanglands.SplitsOnAffines.app_surjective`: sections lift over affine opens.
* `ClassicalLanglands.SplitsOnAffines.of_shortExact_middle`: extensions split.
* `ClassicalLanglands.splitsOnAffines_of_isQuasicoherent`: quasi-coherent modules split.
* `ClassicalLanglands.isAcyclicClass_pushforward_splitsOnAffines`: the adapted class.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands

variable {X Y : Scheme.{u}}

/-- Restriction of a section of an abelian sheaf. -/
abbrev sheafRes (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) {U V : X.Opens} (h : V ≤ U)
    (s : F.obj.obj (op U)) : F.obj.obj (op V) :=
  F.obj.map (homOfLE h).op s

lemma sheafRes_sheafRes (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) {U V W : X.Opens}
    (h : W ≤ V) (h' : V ≤ U) (s : F.obj.obj (op U)) :
    sheafRes F h (sheafRes F h' s) = sheafRes F (h.trans h') s :=
  (ConcreteCategory.congr_hom (F.obj.map_comp (homOfLE h').op (homOfLE h).op) s).symm

lemma app_sheafRes {F G : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat} (φ : F ⟶ G) {U V : X.Opens}
    (h : V ≤ U) (s : F.obj.obj (op U)) :
    φ.hom.app (op V) (sheafRes F h s) = sheafRes G h (φ.hom.app (op U) s) :=
  NatTrans.naturality_apply φ.hom (homOfLE h).op s

/-- Every section over `D(a) ⊓ D(b)`, for coprime functions `a`, `b` on an affine open inside the
preimage under `g` of an affine open, is a difference of sections over `D(a)` and `D(b)`. -/
def SplitsOnAffines (g : X ⟶ Y) (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U → ∀ V : Y.Opens, IsAffineOpen V → U ≤ g ⁻¹ᵁ V →
    ∀ a b : Γ(X, U), IsCoprime a b →
    ∀ s : F.obj.obj (op (X.basicOpen a ⊓ X.basicOpen b)),
      ∃ (x : F.obj.obj (op (X.basicOpen a))) (y : F.obj.obj (op (X.basicOpen b))),
        sheafRes F (inf_le_left : X.basicOpen a ⊓ X.basicOpen b ≤ X.basicOpen a) x -
          sheafRes F (inf_le_right : X.basicOpen a ⊓ X.basicOpen b ≤ X.basicOpen b) y = s

variable {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat)} {g : X ⟶ Y}

lemma g_app_f_app (U : X.Opens) (s : S.X₁.obj.obj (op U)) :
    S.g.hom.app (op U) (S.f.hom.app (op U) s) = 0 := by
  change ((S.f ≫ S.g).hom.app (op U)) s = 0
  rw [S.zero]
  rfl

/-- **Lifting sections.** If the first term of a short exact sequence splits on affines, the
sections of the last term over an affine open lift to the middle term: the functions `a` over
whose `D(a)` a given section lifts form an ideal, which generates the unit ideal. -/
theorem SplitsOnAffines.app_surjective (hS : S.ShortExact) (h₁ : SplitsOnAffines g S.X₁)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hUV : U ≤ g ⁻¹ᵁ V) :
    Function.Surjective (S.g.hom.app (op U)) := by
  intro s
  let Lifts : X.Opens → Prop := fun V ↦ ∀ h : V ≤ U,
    ∃ t, S.g.hom.app (op V) t = sheafRes S.X₃ h s
  have hmono : ∀ {V W : X.Opens}, W ≤ V → V ≤ U → Lifts V → Lifts W := fun {V W} hWV hVU h hWU ↦ by
    obtain ⟨t, ht⟩ := h hVU
    exact ⟨sheafRes S.X₂ hWV t, by rw [app_sheafRes, ht, sheafRes_sheafRes]⟩
  let I : Ideal Γ(X, U) :=
    { carrier := {a | Lifts (X.basicOpen a)}
      zero_mem' := fun h ↦ by
        refine ⟨0, ?_⟩
        rw [map_zero]
        refine TopCat.Sheaf.eq_of_locally_eq' S.X₃ (fun i : Empty ↦ i.elim) _ (fun i ↦ i.elim)
          ?_ _ _ (fun i ↦ i.elim)
        rw [X.basicOpen_zero]
        exact bot_le
      smul_mem' := fun c a ha ↦ hmono (by rw [smul_eq_mul, X.basicOpen_mul]; exact inf_le_right)
        (X.basicOpen_le a) ha
      add_mem' := fun {a b} ha hb hW ↦ by
        let W := X.basicOpen (a + b)
        let ρ : Γ(X, U) → Γ(X, W) := fun r ↦ X.presheaf.map (homOfLE hW).op r
        have hunit : IsUnit (ρ (a + b)) :=
          RingedSpace.isUnit_res_basicOpen X.toLocallyRingedSpace.toRingedSpace (a + b)
        have hsum : ρ (a + b) = ρ a + ρ b := map_add _ _ _
        obtain ⟨i, hi⟩ := hunit.exists_left_inv
        have hco : IsCoprime (ρ a) (ρ b) := ⟨i, i, by rw [← hi, hsum, mul_add]⟩
        have hcov : W ≤ X.basicOpen (ρ a) ⊔ X.basicOpen (ρ b) := by
          refine le_trans ?_ (X.basicOpen_add_le (ρ a) (ρ b))
          rw [← hsum, X.basicOpen_of_isUnit hunit]
        have hDa : X.basicOpen (ρ a) ≤ X.basicOpen a := (X.basicOpen_res _ _).trans_le inf_le_right
        have hDb : X.basicOpen (ρ b) ≤ X.basicOpen b := (X.basicOpen_res _ _).trans_le inf_le_right
        obtain ⟨ta, hta⟩ := hmono hDa (X.basicOpen_le a) ha ((X.basicOpen_le _).trans hW)
        obtain ⟨tb, htb⟩ := hmono hDb (X.basicOpen_le b) hb ((X.basicOpen_le _).trans hW)
        obtain ⟨d, hd⟩ := TopCat.Sheaf.sections_exact_of_left_exact hS.1 hS.2
          (sheafRes S.X₂ (inf_le_left : X.basicOpen (ρ a) ⊓ X.basicOpen (ρ b) ≤ _) ta -
            sheafRes S.X₂ inf_le_right tb)
          (by rw [map_sub, app_sheafRes, app_sheafRes, hta, htb, sheafRes_sheafRes,
            sheafRes_sheafRes, sub_self])
        obtain ⟨p, q, hpq⟩ := h₁ W (hU.basicOpen _) V hV
          ((X.basicOpen_le _).trans hUV) _ _ hco d
        let V : Bool → X.Opens := fun i ↦ cond i (X.basicOpen (ρ a)) (X.basicOpen (ρ b))
        let sf : ∀ i, S.X₂.obj.obj (op (V i)) := fun i ↦ match i with
          | true => ta - S.f.hom.app _ p
          | false => tb - S.f.hom.app _ q
        have hle : ∀ i, V i ≤ W := fun i ↦ by cases i <;> exact X.basicOpen_le _
        have hVW : W ≤ iSup V := hcov.trans (sup_le (le_iSup V true) (le_iSup V false))
        have hab : sheafRes S.X₂ inf_le_left (sf true) =
            sheafRes S.X₂ (inf_le_right : V true ⊓ V false ≤ V false) (sf false) := by
          have hd' : S.f.hom.app _ (sheafRes S.X₁ inf_le_left p - sheafRes S.X₁ inf_le_right q) =
              sheafRes S.X₂ inf_le_left ta - sheafRes S.X₂ inf_le_right tb := by rw [hpq, hd]
          simp only [sf, map_sub, app_sheafRes] at hd' ⊢
          rw [sub_eq_sub_iff_add_eq_add] at hd' ⊢
          rw [← hd', add_comm]
        obtain ⟨t, ht, -⟩ := S.X₂.existsUnique_gluing' V W (fun i ↦ homOfLE (hle i)) hVW sf (by
          rintro (_ | _) (_ | _)
          · rfl
          · have h' := congrArg (sheafRes S.X₂ (inf_comm (V false) (V true)).le) hab
            rw [sheafRes_sheafRes, sheafRes_sheafRes] at h'
            exact h'.symm
          · exact hab
          · rfl)
        refine ⟨t, TopCat.Sheaf.eq_of_locally_eq' S.X₃ V W (fun i ↦ homOfLE (hle i)) hVW _ _
          fun i ↦ ?_⟩
        change sheafRes S.X₃ (hle i) _ = sheafRes S.X₃ (hle i) (sheafRes S.X₃ hW s)
        have hti : sheafRes S.X₂ (hle i) t = sf i := ht i
        rw [← app_sheafRes, hti, sheafRes_sheafRes]
        cases i
        · change S.g.hom.app _ (tb - S.f.hom.app _ q) = _
          rw [map_sub, g_app_f_app, sub_zero, htb]
        · change S.g.hom.app _ (ta - S.f.hom.app _ p) = _
          rw [map_sub, g_app_f_app, sub_zero, hta] }
  have hI : I = ⊤ := by
    rw [← Ideal.span_eq I, ← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    have := (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).1
      ((TopCat.Sheaf.isLocallySurjective_iff_epi S.g).2 hS.epi_g) U s x hx
    obtain ⟨V, hVU, ⟨t, ht⟩, hxV⟩ := this
    obtain ⟨a, haV, hxa⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    have ha : a ∈ I := hmono haV hVU fun _ ↦ ⟨t, ht⟩
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hxa⟩
  have h1 : Lifts (X.basicOpen (1 : Γ(X, U))) := show (1 : Γ(X, U)) ∈ I from hI ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := h1 (X.basicOpen_le _)
  refine ⟨sheafRes S.X₂ X.basicOpen_one.ge t, ?_⟩
  rw [app_sheafRes, ht, sheafRes_sheafRes]
  exact ConcreteCategory.congr_hom (S.X₃.obj.map_id (op U)) s

/-- An extension of sheaves splitting on affines splits on affines. -/
theorem SplitsOnAffines.of_shortExact_middle (hS : S.ShortExact) (h₁ : SplitsOnAffines g S.X₁)
    (h₃ : SplitsOnAffines g S.X₃) : SplitsOnAffines g S.X₂ := by
  intro U hU V hV hUV a b hab s
  obtain ⟨x, y, hxy⟩ := h₃ U hU V hV hUV a b hab (S.g.hom.app _ s)
  obtain ⟨x', rfl⟩ := h₁.app_surjective hS (hU.basicOpen a) hV ((X.basicOpen_le a).trans hUV) x
  obtain ⟨y', rfl⟩ := h₁.app_surjective hS (hU.basicOpen b) hV ((X.basicOpen_le b).trans hUV) y
  obtain ⟨d, hd⟩ := TopCat.Sheaf.sections_exact_of_left_exact hS.1 hS.2
    (s - (sheafRes S.X₂ inf_le_left x' - sheafRes S.X₂ inf_le_right y'))
    (by rw [map_sub, map_sub, app_sheafRes, app_sheafRes, hxy, sub_self])
  obtain ⟨p, q, rfl⟩ := h₁ U hU V hV hUV a b hab d
  refine ⟨x' + S.f.hom.app _ p, y' + S.f.hom.app _ q, ?_⟩
  rw [map_sub, app_sheafRes, app_sheafRes] at hd
  rw [eq_sub_iff_add_eq] at hd
  refine Eq.trans ?_ hd
  simp only [sheafRes, map_add]
  abel

/-- The last term of a short exact sequence splits on affines when the first two do. -/
theorem SplitsOnAffines.of_shortExact (hS : S.ShortExact) (h₁ : SplitsOnAffines g S.X₁)
    (h₂ : SplitsOnAffines g S.X₂) : SplitsOnAffines g S.X₃ := by
  intro U hU V hV hUV a b hab s
  have hD : IsAffineOpen (X.basicOpen a ⊓ X.basicOpen b) := by
    rw [← X.basicOpen_mul]
    exact hU.basicOpen _
  obtain ⟨t, rfl⟩ := h₁.app_surjective hS hD hV
    ((inf_le_left.trans (X.basicOpen_le a)).trans hUV) s
  obtain ⟨x, y, rfl⟩ := h₂ U hU V hV hUV a b hab t
  exact ⟨S.g.hom.app _ x, S.g.hom.app _ y, by rw [map_sub, app_sheafRes, app_sheafRes]⟩

/-- Splitting passes along isomorphisms. -/
theorem SplitsOnAffines.of_iso {F G : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat} (e : F ≅ G)
    (h : SplitsOnAffines g F) : SplitsOnAffines g G := by
  intro U hU V hV hUV a b hab s
  obtain ⟨x, y, hxy⟩ := h U hU V hV hUV a b hab (e.inv.hom.app _ s)
  refine ⟨e.hom.hom.app _ x, e.hom.hom.app _ y, ?_⟩
  rw [← app_sheafRes, ← app_sheafRes, ← map_sub, hxy]
  change ((e.inv ≫ e.hom).hom.app _) s = s
  rw [e.inv_hom_id]
  rfl

/-- Flasque sheaves split on affines. -/
theorem splitsOnAffines_of_isFlasque {F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat}
    (hF : TopCat.Sheaf.IsFlasque F) : SplitsOnAffines g F := by
  intro U _ V _ _ a b _ s
  obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    (hF.epi (homOfLE (inf_le_left : X.basicOpen a ⊓ X.basicOpen b ≤ X.basicOpen a)).op) s
  exact ⟨x, 0, ((congrArg _ (map_zero (F.obj.map _).hom)).trans (sub_zero _)).trans hx⟩

/-- A sheaf all whose sections on affine opens come from subsheaves splitting on affines splits
on affines. -/
theorem splitsOnAffines_of_exists_app_eq {F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat}
    {ι : Type*} (G : ι → TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) (φ : ∀ i, G i ⟶ F)
    (hG : ∀ i, SplitsOnAffines g (G i))
    (hF : ∀ U : X.Opens, IsAffineOpen U → ∀ s, ∃ i t, (φ i).hom.app (op U) t = s) :
    SplitsOnAffines g F := by
  intro U hU V hV hUV a b hab s
  have hD : IsAffineOpen (X.basicOpen a ⊓ X.basicOpen b) := by
    rw [← X.basicOpen_mul]
    exact hU.basicOpen _
  obtain ⟨i, t, rfl⟩ := hF _ hD s
  obtain ⟨x, y, rfl⟩ := hG i U hU V hV hUV a b hab t
  exact ⟨(φ i).hom.app _ x, (φ i).hom.app _ y, by rw [map_sub, app_sheafRes, app_sheafRes]⟩

/-- The underlying abelian sheaf of a quasi-coherent module splits on affines. -/
theorem splitsOnAffines_of_isQuasicoherent (M : X.Modules) [M.IsQuasicoherent] :
    SplitsOnAffines g (Scheme.Modules.toAbSheaf.obj M) :=
  fun _ hU _ _ _ _ _ hab s ↦
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := M) hU).exists_res_sub_res_eq hab s

section Pushforward

variable (g) {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- A sheaf of modules over any sheaf of rings on a scheme has split sections over `g` if its
underlying abelian sheaf splits on affines over `g`. -/
def HasSplitSections : ObjectProperty (SheafOfModules.{u} R') :=
  fun M ↦ SplitsOnAffines g ((SheafOfModules.toSheaf R').obj M)

variable {g} in

/-- The sections of the last term of a short exact sequence over affine opens lift if the first
term splits on affines. -/
theorem HasSplitSections.app_surjective {T : ShortComplex (SheafOfModules.{u} R')}
    (hT : T.ShortExact) (h : HasSplitSections g T.X₁) {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (hUV : U ≤ g ⁻¹ᵁ V) :
    Function.Surjective (T.g.val.app (op U)) :=
  SplitsOnAffines.app_surjective (shortExact_map_toSheaf hT) h hU hV hUV

/-- **Sheaves splitting on affines are adapted to direct image along affine morphisms.** So their
derived direct image is their direct image. -/
theorem isAcyclicClass_pushforward_splitsOnAffines [IsAffineHom g]
    (φ : R ⟶ ((Opens.map g.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R') :
    (SheafOfModules.pushforward.{u} φ).IsAcyclicClass (HasSplitSections g) where
  of_isZero {M} hM := splitsOnAffines_of_isFlasque
    ((isAcyclicClass_pushforward φ).of_isZero hM).isFlasque_toSheaf
  of_injective I _ := splitsOnAffines_of_isFlasque
    ((isAcyclicClass_pushforward φ).of_injective I).isFlasque_toSheaf
  of_iso e h := h.of_iso ((SheafOfModules.toSheaf R').mapIso e)
  biprod {M N} hM hN := SplitsOnAffines.of_shortExact_middle
    (shortExact_map_toSheaf (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact) hM hN
  epi_map {T} hT h := by
    refine (SheafOfModules.toSheaf R).epi_of_epi_map ?_
    let g' := (SheafOfModules.toSheaf R).map ((SheafOfModules.pushforward φ).map T.g)
    have hloc : TopCat.Presheaf.IsLocallySurjective g'.hom := by
      refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun V s x hx ↦ ?_
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
      obtain ⟨t, ht⟩ := h.app_surjective hT (hW.preimage g) hW le_rfl
        (((SheafOfModules.toSheaf R).obj _).obj.map (homOfLE hWV).op s)
      exact ⟨W, hWV, ⟨t, ht⟩, hxW⟩
    exact (TopCat.Sheaf.isLocallySurjective_iff_epi g').1 hloc
  of_shortExact {T} hT h₁ h₂ := SplitsOnAffines.of_shortExact (shortExact_map_toSheaf hT) h₁ h₂

end Pushforward

end ClassicalLanglands

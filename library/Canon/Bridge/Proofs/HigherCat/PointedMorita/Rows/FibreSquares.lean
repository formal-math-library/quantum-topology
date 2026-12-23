/-
Homotopy pullback squares of fibres of the images of the row at `(0, …, 0)`.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CoreProducts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibreLevels
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.DegeneracyLevels
import Canon.HigherCat.GammaComplete

/-!
# Squares of fibres of the images

Let the rows present a complete `S`.  Over every pointed finite set the fibres of the images of
the row at `(0, …, 0)`, with the cores of maps out of any simplex, are the levels of `S` up to
weak equivalence.  So they satisfy the Segal condition in every entry of the multi-index, and the
degeneracy from the row at `(0, …, 0)` is a homotopy monomorphism on them.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_coreMap_imageFibre_segal`
* `HigherCat.Bridge.isHomotopyPullback_coreMap_imageFibre_degeneracy`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}

/-- The two cores give the same homotopy pullback squares. -/
theorem isHomotopyPullback_coreMap_iff_sset {W X Y Z : SSet.{u}} [Quasicategory W]
    [Quasicategory X] [Quasicategory Y] [Quasicategory Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) :
    IsHomotopyPullback (coreMap a) (coreMap b) (coreMap f) (coreMap g) ↔
      IsHomotopyPullback (SSet.coreMap a) (SSet.coreMap b) (SSet.coreMap f) (SSet.coreMap g) := by
  have hiso : ∀ (A : SSet.{u}) [Quasicategory A],
      IsWeakEquivalence (Subcomplex.homOfLE (core_eq_core A).le) := fun A _ => by
    have : IsIso (Subcomplex.homOfLE (core_eq_core A).le) :=
      ⟨Subcomplex.homOfLE (core_eq_core A).ge, rfl, rfl⟩
    exact isWeakEquivalence_of_isIso _
  exact isHomotopyPullback_iff_of_isWeakEquivalence (hiso W) (hiso X) (hiso Y) (hiso Z)
    ((cancel_mono (SSet.core X).ι).1 rfl) ((cancel_mono (SSet.core Y).ι).1 rfl)
    ((cancel_mono (SSet.core Z).ι).1 rfl) ((cancel_mono (SSet.core Z).ι).1 rfl)
    (by rw [← InfinityCat.coreMap_comp, ← InfinityCat.coreMap_comp, w])
    (by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, w])

/-- A levelwise weak equivalence keeps the homotopy pullback squares of levels. -/
theorem isHomotopyPullback_map_iff_of_natTrans {C : Type*} [Category C] {A B : C ⥤ SSet.{u}}
    (η : A ⟶ B) (hη : ∀ c, IsWeakEquivalence (η.app c)) {W X Y Z : C} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) :
    IsHomotopyPullback (A.map a) (A.map b) (A.map f) (A.map g) ↔
      IsHomotopyPullback (B.map a) (B.map b) (B.map f) (B.map g) :=
  isHomotopyPullback_iff_of_isWeakEquivalence (hη W) (hη X) (hη Y) (hη Z) (η.naturality a)
    (η.naturality b) (η.naturality f) (η.naturality g)
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])

/-- Every object of the nerve of pointed finite sets is that of a natural number. -/
theorem exists_eq_pt (c : NFin.{u} _⦋0⦌) : ∃ k : ℕ, c = NFin.pt k :=
  ⟨(nerveEquiv c).down, (Equiv.symm_apply_apply nerveEquiv c).symm⟩

/-- A map between rows keeps the projections of the images. -/
theorem imageRow_map_proj (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) {l l' : Fin m → SimplexCategory}
    (w : l ⟶ l') :
    (imageRow 𝒱).map w.op ≫ ((imageRowProj π).app (op l) : (imageRow 𝒱).obj (op l) ⟶ NFin.{u}) =
      (imageRowProj π).app (op l') :=
  ((imageRowProj π).naturality w.op).trans (Category.comp_id _)

/-- The map of fibres given by a map between rows. -/
noncomputable abbrev imageFibreMap (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : ℕ)
    {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    (imageFibre π k l' : SSet.{u}) ⟶ (imageFibre π k l : SSet.{u}) :=
  fibreOverMap ((imageRow 𝒱).map w.op) (imageRow_map_proj π w) (NFin.pt k)

/-- The map of fibres, inside the rows. -/
theorem imageFibreMap_incl (k : ℕ) {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    imageFibreMap π k w ≫ imageFibreIncl π k l = imageFibreIncl π k l' ≫ 𝒱.map w.op := by
  rw [fibreOverMap_ι_assoc, Category.assoc, (imageRowIncl 𝒱).naturality]

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)}

/-- The identifications of levels with cores of maps into fibres commute with maps of rows. -/
theorem levelEquiv_comm {ι : Y ⟶ rowsAmbient 𝒱 0} {k : ℕ}
    {K K' : Fin (0 + 1 + m) → SimplexCategory} {u : Fin (0 + 1) → SimplexCategory}
    {l l' : Fin m → SimplexCategory} {hu : (takeFunctor (0 + 1) m).obj K = u}
    {hu' : (takeFunctor (0 + 1) m).obj K' = u} {hl : (dropFunctor (0 + 1) m).obj K = l}
    {hl' : (dropFunctor (0 + 1) m).obj K' = l'} {g : K ⟶ K'} {w : l ⟶ l'}
    (hgu : (takeFunctor (0 + 1) m).map g = eqToHom (hu.trans hu'.symm))
    (hgl : (dropFunctor (0 + 1) m).map g = eqToHom hl ≫ w ≫ eqToHom hl'.symm)
    {E : (Y.obj (k : SegalGamma)).obj (op K) ⟶ (SSet.core ((ihom (SSet.stdSimplex.{u}.obj
      (u (Fin.last 0)))).obj (imageFibre π k l : SSet.{u})) : SSet.{u})}
    {E' : (Y.obj (k : SegalGamma)).obj (op K') ⟶ (SSet.core ((ihom (SSet.stdSimplex.{u}.obj
      (u (Fin.last 0)))).obj (imageFibre π k l' : SSet.{u})) : SSet.{u})}
    (hE : E ≫ (SSet.core _).ι ≫ (ihom _).map (imageFibreIncl π k l) = levelEval ι k hu hl)
    (hE' : E' ≫ (SSet.core _).ι ≫ (ihom _).map (imageFibreIncl π k l') = levelEval ι k hu' hl') :
    (Y.obj (k : SegalGamma)).map g.op ≫ E =
      E' ≫ SSet.coreMap ((ihom _).map (imageFibreMap π k w)) := by
  refine (cancel_mono ((SSet.core _).ι ≫
    (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).map (imageFibreIncl π k l))).1 ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hE).trans
    (levelEval_naturality ι k (hu' := hu') (hl' := hl') hgu hgl))).trans ?_
  rw [← hE']
  simp only [Category.assoc]
  refine congrArg (E' ≫ ·) ?_
  rw [← Category.assoc (SSet.coreMap _)]
  refine Eq.trans ?_ (congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _).symm)
  refine Eq.trans (congrArg (_ ≫ ·) ((ihom _).map_comp _ _).symm) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans (congrArg _ ?_) ((ihom _).map_comp _ _))
  exact (imageFibreMap_incl k w).symm

/-- Components of a slice of multi-indices outside and inside the last entries. -/
theorem sliceFunctor_append_take_drop (u : Fin (0 + 1) → SimplexCategory) (i : Fin m)
    (l : Fin m → SimplexCategory) :
    sliceFunctor (Fin.natAdd (0 + 1) i) (Fin.append u l) ⋙ takeFunctor (0 + 1) m =
        (Functor.const _).obj u ∧
      sliceFunctor (Fin.natAdd (0 + 1) i) (Fin.append u l) ⋙ dropFunctor (0 + 1) m =
        sliceFunctor i l := by
  have key : ∀ {p : ℕ} (F G : SimplexCategory ⥤ (Fin p → SimplexCategory)),
      (∀ s, F ⋙ Pi.eval _ s = G ⋙ Pi.eval _ s) → F = G := fun F G h =>
    CategoryTheory.Functor.ext (fun x => funext fun s => Functor.congr_obj (h s) x) fun x y φ =>
      funext fun s => (Functor.congr_hom (h s) φ).trans (by
        show _ = (eqToHom _ : F.obj x ⟶ G.obj x) s ≫ G.map φ s ≫
          (eqToHom _ : G.obj y ⟶ F.obj y) s
        rw [eqToHom_pi_apply, eqToHom_pi_apply]
        rfl)
  refine ⟨key _ _ fun s => ?_, key _ _ fun s => ?_⟩
  · show (if Fin.castAdd m s = Fin.natAdd (0 + 1) i then _ else
      (Functor.const SimplexCategory).obj (Fin.append u l (Fin.castAdd m s))) = _
    rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this; omega), Fin.append_left]
    rfl
  · show (if Fin.natAdd (0 + 1) s = Fin.natAdd (0 + 1) i then _ else
      (Functor.const SimplexCategory).obj (Fin.append u l (Fin.natAdd (0 + 1) s))) =
        if s = i then _ else _
    simp only [Fin.append_right, Fin.natAdd_inj]

/-- The images of the row at `(0, …, 0)` are Segal in every entry of the multi-index, over every
pointed finite set. -/
theorem isHomotopyPullback_coreMap_imageFibre_segal (hS : IsSymmetricMonoidalComplete S)
    (h : IsRowPresentation π S) (c : NFin.{u} _⦋0⦌) (j : ℕ) (i : Fin m)
    (l : Fin m → SimplexCategory) (p q : ℕ) :
    let φ₁ := (sliceFunctor i l).map (SimplexCategory.subinterval (n := p + q) 0 p (by omega))
    let φ₂ := (sliceFunctor i l).map (SimplexCategory.subinterval (n := p + q) p q le_rfl)
    let ψ₁ := (sliceFunctor i l).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))
    let ψ₂ := (sliceFunctor i l).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)
    IsHomotopyPullback
      (coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map φ₁.op) (imageRow_map_proj π φ₁) c)))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map φ₂.op) (imageRow_map_proj π φ₂) c)))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map ψ₁.op) (imageRow_map_proj π ψ₁) c)))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map ψ₂.op) (imageRow_map_proj π ψ₂) c))) := by
  intro φ₁ φ₂ ψ₁ ψ₂
  obtain ⟨k, rfl⟩ := exists_eq_pt c
  obtain ⟨hπ, Y, B, ii, jj, ⟨ι, hι⟩, hwe⟩ := id h
  let u : Fin (0 + 1) → SimplexCategory := fun _ => ⦋j⦌
  let F := sliceFunctor (Fin.natAdd (0 + 1) i) (Fin.append u l)
  obtain ⟨hFu, hFl⟩ := sliceFunctor_append_take_drop u i l
  have e : SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p) ≫
      SimplexCategory.subinterval (n := p + q) 0 p (by omega) =
        SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 ≫ SimplexCategory.subinterval (n := p + q) p q le_rfl := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    simp [SimplexCategory.subinterval, SimplexCategory.const, SimplexCategory.comp_toOrderHom]
    exact (Nat.zero_add p).symm
  have hS' : IsHomotopyPullback
      (((S.obj (k : SegalGamma)) : _ ⥤ _).map
        (F.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).op)
      ((S.obj (k : SegalGamma)).map
        (F.map (SimplexCategory.subinterval (n := p + q) p q le_rfl)).op)
      ((S.obj (k : SegalGamma)).map (F.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))).op)
      ((S.obj (k : SegalGamma)).map (F.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)).op) :=
    ((hS.2 (k : SegalGamma)).1.1 (Fin.natAdd (0 + 1) i) (Fin.append u l)).2 p q
  have hw : (F.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).op ≫
      (F.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))).op =
      (F.map (SimplexCategory.subinterval (n := p + q) p q le_rfl)).op ≫
      (F.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)).op := by
    rw [← op_comp, ← op_comp, ← F.map_comp, ← F.map_comp, e]
  have hY := (isHomotopyPullback_map_iff_of_natTrans (jj.app (k : SegalGamma))
    (fun K => (hwe (k : SegalGamma) K).2) hw).2
    ((isHomotopyPullback_map_iff_of_natTrans (ii.app (k : SegalGamma))
      (fun K => (hwe (k : SegalGamma) K).1) hw).1 hS')
  have hu : ∀ a, (takeFunctor (0 + 1) m).obj (F.obj a) = u := fun a => Functor.congr_obj hFu a
  have hl : ∀ a, (dropFunctor (0 + 1) m).obj (F.obj a) = (sliceFunctor i l).obj a := fun a =>
    Functor.congr_obj hFl a
  choose E hE₁ hE₂ using fun a => exists_levelEquiv hπ hι k (hu a) (hl a)
  have := fun l => quasicategory_imageFibre hπ k l
  have hgu : ∀ {a b : SimplexCategory} (φ : a ⟶ b),
      (takeFunctor (0 + 1) m).map (F.map φ) = eqToHom ((hu a).trans (hu b).symm) := fun φ =>
    (Functor.congr_hom hFu φ).trans (by simp)
  have comm : ∀ {a b : SimplexCategory} (φ : a ⟶ b),
      (Y.obj (k : SegalGamma)).map (F.map φ).op ≫ E a =
        E b ≫ SSet.coreMap ((ihom _).map (imageFibreMap π k ((sliceFunctor i l).map φ))) :=
    fun φ => levelEquiv_comm (hgu φ) (Functor.congr_hom hFl φ) (hE₂ _) (hE₂ _)
  have w : (ihom (Δ[j] : SSet.{u})).map (imageFibreMap π k φ₁) ≫
      (ihom (Δ[j] : SSet.{u})).map (imageFibreMap π k ψ₁) =
      (ihom (Δ[j] : SSet.{u})).map (imageFibreMap π k φ₂) ≫
      (ihom (Δ[j] : SSet.{u})).map (imageFibreMap π k ψ₂) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine congrArg _ ((fibreOverMap_comp _ _ _ _ _).trans
      (Eq.trans ?_ (fibreOverMap_comp _ _ _ _ _).symm))
    congr 1
    simp only [φ₁, φ₂, ψ₁, ψ₂, ← CategoryTheory.Functor.map_comp, ← op_comp, e]
  refine (isHomotopyPullback_coreMap_iff_sset w).2 ?_
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (hE₁ _) (hE₁ _) (hE₁ _) (hE₁ _) (comm _)
    (comm _) (comm _) (comm _)
    (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hw])
    (by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, w])).1 hY

/-- A map of multi-indices which keeps the first entries lowers trailing entries to `0` if its
last entries do. -/
theorem isIso_or_of_take_drop {K K' : Fin (0 + 1 + m) → SimplexCategory} {g : K ⟶ K'}
    (hu : ∀ i, IsIso ((takeFunctor (0 + 1) m).map g i))
    (hw : ∀ i, IsIso ((dropFunctor (0 + 1) m).map g i) ∨
      ∀ j, i ≤ j → (dropFunctor (0 + 1) m).obj K' j = ⦋0⦌) :
    ∀ i, IsIso (g i) ∨ ∀ j, i ≤ j → K' j = ⦋0⦌ := by
  intro i
  induction i using Fin.addCases with
  | left i => exact Or.inl (hu i)
  | right i =>
    refine (hw i).imp id fun hz j hj => ?_
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hj
      omega
    | right j =>
      refine hz j ?_
      rw [Fin.le_def, Fin.val_natAdd, Fin.val_natAdd] at hj
      rw [Fin.le_def]
      omega

/-- The degeneracy from the row at `(0, …, 0)` is a homotopy monomorphism on the fibres of the
images over every pointed finite set. -/
theorem isHomotopyPullback_coreMap_imageFibre_degeneracy (hS : IsSymmetricMonoidalComplete S)
    (h : IsRowPresentation π S) (c : NFin.{u} _⦋0⦌) (j : ℕ) (l : Fin m → SimplexCategory) :
    let G := fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c
    IsHomotopyPullback (coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map G)) (coreMap ((ihom (Δ[j] : SSet.{u})).map G)) := by
  intro G
  obtain ⟨k, rfl⟩ := exists_eq_pt c
  obtain ⟨hπ, Y, B, ii, jj, ⟨ι, hι⟩, hwe⟩ := id h
  obtain ⟨K, K', g, hu, hu', hl, hl', hgu, hgl⟩ :=
    exists_hom_take_drop (fun _ : Fin (0 + 1) => ⦋j⦌) (toZero l)
  have hg := isIso_or_of_take_drop (fun i => by rw [hgu, eqToHom_pi_apply]; infer_instance)
    (fun _ => Or.inr fun s _ => congrFun hl' s)
  have hY : IsHomotopyPullback (𝟙 _) (𝟙 _) ((Y.obj (k : SegalGamma)).map g.op)
      ((Y.obj (k : SegalGamma)).map g.op) :=
    (isHomotopyPullback_diag_iff_of_isWeakEquivalence (hwe (k : SegalGamma) (op K')).2
      (hwe (k : SegalGamma) (op K)).2 ((jj.app (k : SegalGamma)).naturality g.op)).2
      ((isHomotopyPullback_diag_iff_of_isWeakEquivalence (hwe (k : SegalGamma) (op K')).1
        (hwe (k : SegalGamma) (op K)).1 ((ii.app (k : SegalGamma)).naturality g.op)).1
        (isHomotopyPullback_diag_map_of_isIso_or (n := 1 + m) (hS.2 (k : SegalGamma)) g hg))
  obtain ⟨E, hE, hE'⟩ := exists_levelEquiv hπ hι k hu hl
  obtain ⟨E₀, hE₀, hE₀'⟩ := exists_levelEquiv hπ hι k hu' hl'
  have := fun l => quasicategory_imageFibre hπ k l
  refine (isHomotopyPullback_coreMap_iff_sset rfl).2 ?_
  rw [CategoryTheory.Functor.map_id, SSet.coreMap_id]
  exact (isHomotopyPullback_diag_iff_of_isWeakEquivalence hE₀ hE
    (levelEquiv_comm (hu := hu) (hu' := hu') (hl := hl) (hl' := hl') hgu hgl hE' hE₀')).1 hY

end HigherCat.Bridge

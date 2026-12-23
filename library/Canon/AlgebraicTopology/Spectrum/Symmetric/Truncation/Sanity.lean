import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation
import Canon.Lemmas.FoundationalLemmas.SymmetricTruncation.Adjunction
import Canon.Lemmas.FoundationalLemmas.SymmetricTruncation.PiLevel
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Yoneda

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.SymmetricSpectrum.Sanity

/-- In `Sp_{≤0}` a morphism is determined by its level-`0` component. -/
theorem truncated_zero_hom_ext {E F : Truncated.{u} 0} (f g : E ⟶ F) (h : f.app 0 = g.app 0) :
    f = g :=
  Truncated.Hom.ext (funext fun i => match i with
    | ⟨0, _⟩ => h
    | ⟨n + 1, hn⟩ => absurd hn (by omega))

/-- Every pointed simplicial set `K` is a `0`-truncated symmetric spectrum with level `0` (and its
basepoint) equal to `K`: `Σ₀` is trivial and there are no structure maps. -/
theorem truncated_zero_of_pointed (K : PointedSSet.{u}) :
    ∃ E : Truncated.{u} 0, Under.mk (E.base 0) = K :=
  ⟨{ X := fun _ => K.right
     base := fun _ => K.hom
     act := fun _ => 1
     act_base := fun _ _ => Category.comp_id _
     σ := fun n h => absurd h (by omega)
     σ_base := fun n h => absurd h (by omega)
     σ_boundary := fun n h => absurd h (by omega)
     equivariant := fun n m h γ τ j x v => by
       obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
       rfl }, rfl⟩

/-- Both end points of the circle coordinate go to the base point: the structure map is defined on
`Xₙ ∧ S¹`, not only on `Xₙ × Δ[1]`. -/
theorem truncated_σ_endpoint {k : ℕ} (E : Truncated.{u} k) (n : ℕ) (h : n + 1 ≤ k)
    (j : SimplexCategoryᵒᵖ) (x : (E.X ⟨n, by omega⟩).obj j) (i : Fin 2) :
    (E.σ n h).app j ⟨x, stdSimplex.const 1 i j⟩ = (E.base ⟨n + 1, by omega⟩).app j PUnit.unit :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (E.σ_boundary n h) j)
    ⟨x, ⟨stdSimplex.const 1 i j, fun hs => by
      obtain ⟨a, ha⟩ := hs (i + 1)
      have e : i = i + 1 := ha
      revert e
      fin_cases i <;> decide⟩⟩

/-- Interchanging the two circle coordinates of a double suspension is the action of the
transposition of `Σ₂`: `σ(σ(x, s), t) = (0 1) σ(σ(x, t), s)`. -/
theorem truncated_two_swap (E : Truncated.{u} 2) (j : SimplexCategoryᵒᵖ) (x : (E.X 0).obj j)
    (s t : (Δ[1] : SSet.{u}).obj j) :
    (E.σ 1 (by omega)).app j ⟨(E.σ 0 (by omega)).app j ⟨x, s⟩, t⟩ =
      (E.act ⟨2, by omega⟩ (Equiv.swap (0 : Fin 2) 1)).hom.app j
        ((E.σ 1 (by omega)).app j ⟨(E.σ 0 (by omega)).app j ⟨x, t⟩, s⟩) := by
  have h := E.equivariant 0 2 (by omega) 1 (Equiv.swap 0 1) j x ![t, s]
  have hb : Equiv.Perm.blockSum 0 2 (1, Equiv.swap 0 1) = Equiv.swap (0 : Fin 2) 1 :=
    Equiv.ext fun i => by fin_cases i <;> rfl
  rw [hb, map_one] at h
  exact h

/-- A morphism out of the `1`-truncated sphere spectrum is determined by its level `0`: every
simplex of `S¹` is a suspension of a vertex of `S⁰`. -/
theorem truncatedSphere_one_hom_ext {Y : Truncated.{u} 1}
    (f g : (truncation 1).obj sphereSpectrum.{u} ⟶ Y) (h : f.app 0 = g.app 0) : f = g := by
  refine Truncated.Hom.ext (funext fun i => ?_)
  match i with
  | ⟨0, _⟩ => exact h
  | ⟨1, _⟩ =>
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun z => ?_)
    match z with
    | none =>
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (f.base 1) j) PUnit.unit).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (g.base 1) j) PUnit.unit).symm
    | some v =>
      have e : (sphereSpectrum.{u}.σ 0).app j ⟨some ⟨Fin.elim0, fun i => i.elim0⟩, v.1 0⟩ =
          some v := by
        refine (dif_pos fun i => ?_ : OpenCube.normalize _ = _).trans
          (congrArg some (Subtype.ext (funext fun i => ?_)))
        · fin_cases i; exact v.2 0
        · fin_cases i; rfl
      have hf := ConcreteCategory.congr_hom (NatTrans.congr_app (f.σ 0 le_rfl) j)
        ⟨some ⟨Fin.elim0, fun i => i.elim0⟩, v.1 0⟩
      have hg := ConcreteCategory.congr_hom (NatTrans.congr_app (g.σ 0 le_rfl) j)
        ⟨some ⟨Fin.elim0, fun i => i.elim0⟩, v.1 0⟩
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app h j)
        (some (⟨Fin.elim0, fun i => i.elim0⟩ : OpenCube.{u} 0 j) : (sphereLevel.{u} 0).obj j)
      refine Eq.trans (congrArg ((f.app 1).app j) e.symm) (hf.trans (Eq.trans ?_
        (hg.symm.trans (congrArg ((g.app 1).app j) e))))
      exact congrArg (fun y => (Y.σ 0 le_rfl).app j ⟨y, v.1 0⟩) h0

/-- `τ_{≤k}` forgets exactly the levels above `k`: `τ_{≤k} f = τ_{≤k} g` iff `fₙ = gₙ` for
`n ≤ k`. -/
theorem truncation_map_eq_iff (k : ℕ) {X Y : SSet.SymmetricSpectrum.{u}} (f g : X ⟶ Y) :
    (truncation k).map f = (truncation k).map g ↔ ∀ n, n ≤ k → f.app n = g.app n :=
  ⟨fun h n hn => congrArg (fun φ : (truncation k).obj X ⟶ (truncation k).obj Y =>
      φ.app ⟨n, by omega⟩) h,
    fun h => Truncated.Hom.ext (funext fun i => h i (Nat.lt_succ_iff.mp i.isLt))⟩

/-- `r_k τ_{≤k} X` has level `Xₙ` for `n ≤ k`. -/
theorem rightExtension_truncation_level (k : ℕ) (X : SSet.SymmetricSpectrum.{u}) (n : ℕ)
    (hn : n ≤ k) : Nonempty (((truncation k ⋙ rightExtension k).obj X).X n ≅ X.X n) :=
  ⟨{ hom := { app := fun _ => TypeCat.ofHom fun y => y ⟨hn⟩
              naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
     inv := { app := fun _ => TypeCat.ofHom fun x _ => x
              naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
     hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
     inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl) }⟩

/-- Above level `k`, `(r_k X)ₙ` is the one-point simplicial set. -/
theorem rightExtension_level_subsingleton {k : ℕ} (X : Truncated.{u} k) (n : ℕ) (hn : k < n)
    (j : SimplexCategoryᵒᵖ) : Subsingleton ((((rightExtension k).obj X).X n).obj j) :=
  ⟨fun _ _ => funext fun h => absurd h.down (by omega)⟩

/-- At every level `n ≤ k` (including `n = k`), `(r_k X)ₙ ≅ Xₙ`. -/
theorem rightExtension_level_iso {k : ℕ} (X : Truncated.{u} k) (n : ℕ) (hn : n ≤ k) :
    Nonempty ((((rightExtension k).obj X).X n) ≅ X.X ⟨n, by omega⟩) :=
  ⟨{ hom := { app := fun _ => TypeCat.ofHom fun y => y ⟨hn⟩
              naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
     inv := { app := fun _ => TypeCat.ofHom fun x _ => x
              naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
     hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
     inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl) }⟩

section Concentrated

variable {m : ℕ} (D : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))

/-- Level `n` of the spectrum concentrated in level `m`: `D` for `n = m`, a point else. -/
abbrev ConcLevel (n : ℕ) : SSet.{u} := piLevel (PLift (n = m)) fun _ => D.right.V

/-- The basepoint of `ConcLevel D n`. -/
def concBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ ConcLevel D n where
  app j := TypeCat.ofHom fun z _ => D.hom.hom.app j z
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z => funext fun _ =>
    NatTrans.naturality_apply D.hom.hom θ z

/-- The `Σₙ`-action on `ConcLevel D n`, that of `D` for `n = m`. -/
def concAct (n : ℕ) : Equiv.Perm (Fin n) →* Aut (ConcLevel D n) where
  toFun γ :=
    { hom := piLevelMap fun h => (D.right.ρAut ((finCongr h.down).permCongrHom γ)).hom
      inv := piLevelMap fun h => (D.right.ρAut ((finCongr h.down).permCongrHom γ)).inv
      hom_inv_id := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext
        fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
          (D.right.ρAut ((finCongr h.down).permCongrHom γ)).hom_inv_id j) (y h))
      inv_hom_id := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext
        fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
          (D.right.ρAut ((finCongr h.down).permCongrHom γ)).inv_hom_id j) (y h)) }
  map_one' := Iso.ext (NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext
    fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Iso.hom ((congrArg D.right.ρAut (map_one _)).trans (map_one _))) j) (y h)))
  map_mul' γ δ := Iso.ext (NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y =>
    funext fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Iso.hom ((congrArg D.right.ρAut (map_mul _ γ δ)).trans (map_mul _ _ _))) j) (y h)))

/-- The action on the concentrated levels fixes the base point. -/
theorem concAct_base (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    concBase D n ≫ (concAct D n γ).hom = concBase D n :=
  NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun z => funext fun h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app ((D.hom.comm
      ((finCongr h.down).permCongrHom γ)).symm.trans (Category.id_comp _)) j) z)

/-- A block sum with a permutation of no letters is the permutation itself. -/
theorem blockSum_zero {n : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 0)) :
    Equiv.Perm.blockSum n 0 (γ, τ) = γ :=
  Equiv.ext fun i => by
    refine Fin.addCases (m := n) (n := 0) (fun q => ?_) (fun q => q.elim0) i
    simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
    rfl

/-- The symmetric spectrum concentrated in level `m` with value `D`. -/
def concentrated : SSet.SymmetricSpectrum.{u} where
  X := ConcLevel D
  base := concBase D
  act := concAct D
  act_base := concAct_base D
  σ n := toUnit _ ≫ concBase D (n + 1)
  σ_base n := by rw [← Category.assoc, comp_toUnit]
  σ_boundary n := by rw [← Category.assoc, comp_toUnit]
  equivariant n m' γ τ j x _ := by
    cases m' with
    | zero => exact congrArg (fun g => (concAct D n g).hom.app j x) (blockSum_zero γ τ).symm
    | succ m' =>
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (concAct_base D _ _) j) _).symm

/-- The component at `n = m` of `ConcLevel D n`. -/
def concEval {n : ℕ} (h : n = m) : ConcLevel D n ⟶ D.right.V where
  app _ := TypeCat.ofHom fun z => z ⟨h⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- `ev_m` of the concentrated spectrum is `D`. -/
def concπ : (evaluation m).obj (concentrated D) ⟶ D :=
  Under.homMk ⟨concEval D rfl, fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)⟩
    (Action.Hom.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))

/-- `D` into `ev_m` of the concentrated spectrum. -/
def concι : D ⟶ (evaluation m).obj (concentrated D) :=
  Under.homMk ⟨{ app := fun _ => TypeCat.ofHom fun z _ => z
                 naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl },
      fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)⟩
    (Action.Hom.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))

/-- `D` is a retract of level `m` of the spectrum concentrated there. -/
theorem concι_π : concι D ≫ concπ D = 𝟙 D :=
  Under.UnderMorphism.ext (Action.Hom.ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)))

variable {D} (Y : SSet.SymmetricSpectrum.{u}) (a : D ⟶ (evaluation m).obj Y)

/-- The levels of the extension of `a : D → Yₘ` to the concentrated spectrum. -/
def concLiftApp (n : ℕ) : ConcLevel D n ⟶ Y.X n :=
  if h : n = m then concEval D h ≫ a.right.hom ≫ eqToHom (congrArg Y.X h.symm)
  else toUnit _ ≫ Y.base n

/-- The extension of `a` is `a` in level `m`. -/
theorem concLiftApp_self : concLiftApp Y a m = concEval D rfl ≫ a.right.hom := by
  rw [concLiftApp, dif_pos rfl]
  exact congrArg _ (Category.comp_id _)

/-- The extension of `a` is constant away from level `m`. -/
theorem concLiftApp_ne {n : ℕ} (h : n ≠ m) : concLiftApp Y a n = toUnit _ ≫ Y.base n :=
  dif_neg h

/-- The extension of `a` preserves base points. -/
theorem concLift_base (n : ℕ) : concBase D n ≫ concLiftApp Y a n = Y.base n := by
  by_cases h : n = m
  · subst h
    rw [concLiftApp_self]
    exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Action.Hom.hom (Under.w a)) j) z)
  · rw [concLiftApp_ne Y a h, ← Category.assoc, toUnit_unique (concBase D n ≫ toUnit _) (𝟙 _),
      Category.id_comp]

/-- The extension of `a` is equivariant. -/
theorem concLift_act (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    (concAct D n γ).hom ≫ concLiftApp Y a n = concLiftApp Y a n ≫ (Y.act n γ).hom := by
  by_cases h : n = m
  · subst h
    rw [concLiftApp_self]
    exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (a.right.comm γ) j) (z ⟨rfl⟩))
  · rw [concLiftApp_ne Y a h, ← Category.assoc, comp_toUnit, Category.assoc, Y.act_base]

/-- The extension of `a : D → Yₘ` to the concentrated spectrum, when `Yₘ₊₁` is a point. -/
def concLift (hY : ∀ j, Subsingleton ((Y.X (m + 1)).obj j)) : concentrated D ⟶ Y where
  app := concLiftApp Y a
  base := concLift_base Y a
  act := concLift_act Y a
  σ n := by
    by_cases h : n = m
    · subst h
      exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ => (hY j).elim _ _)
    · change toUnit _ ≫ concBase D (n + 1) ≫ concLiftApp Y a (n + 1) = _
      rw [concLift_base, concLiftApp_ne Y a h]
      exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨_, t⟩ =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.σ_base n) j) ⟨PUnit.unit, t⟩).symm)

/-- Evaluation at `m` takes the extension of `a` back to `a`. -/
theorem concLift_eval (hY : ∀ j, Subsingleton ((Y.X (m + 1)).obj j)) :
    (evaluation m).map (concLift Y a hY) = concπ D ≫ a :=
  Under.UnderMorphism.ext (Action.Hom.ext (concLiftApp_self Y a))

/-- Above level `m`, `(P_m L)ₙ` is the one-point simplicial set. -/
theorem coSemifree_level_subsingleton (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint]
    (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (n : ℕ) (hn : m < n)
    (j : SimplexCategoryᵒᵖ) : Subsingleton ((((coSemifree m).obj L).X n).obj j) := by
  let adj := Adjunction.ofIsLeftAdjoint (evaluation.{u} m)
  let Y := (evaluation.{u} m).rightAdjoint.obj L
  let W := (rightExtension m).obj ((truncation m).obj Y)
  let q : Y ⟶ W :=
    { app := fun _ => { app := fun _ => TypeCat.ofHom fun y _ => y
                        naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
      base := fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      act := fun _ _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      σ := fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl) }
  let r : (evaluation m).obj W ⟶ (evaluation m).obj Y :=
    Under.homMk ⟨{ app := fun _ => TypeCat.ofHom fun w => w ⟨le_refl m⟩
                   naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl },
        fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)⟩
      (Action.Hom.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))
  have hqr : (evaluation m).map q ≫ r = 𝟙 _ := Under.UnderMorphism.ext (Action.Hom.ext
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))
  let g : W ⟶ Y := adj.homEquiv W L (r ≫ adj.counit.app L)
  have hqg : q ≫ g = 𝟙 Y := (adj.homEquiv Y L).symm.injective (by
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc, hqr,
      Category.id_comp])
  have key (y : (Y.X n).obj j) : (g.app n).app j ((q.app n).app j y) = y :=
    congrArg (fun φ : Y ⟶ Y => (φ.app n).app j y) hqg
  exact ⟨fun y y' => (key y).symm.trans ((congrArg ((g.app n).app j)
    ((rightExtension_level_subsingleton _ n hn j).elim _ _)).trans (key y'))⟩

/-- Level `m` of the co-semifree spectrum: `(P_m L)ₘ ≅ L` (the counit of `ev_m ⊣ P_m` is an
isomorphism). -/
theorem coSemifree_level_iso (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint]
    (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) :
    Nonempty (((coSemifree m).obj L).X m ≅ L.right.V) := by
  let adj := Adjunction.ofIsLeftAdjoint (evaluation.{u} m)
  let Y := (evaluation.{u} m).rightAdjoint.obj L
  have hY : ∀ j, Subsingleton ((Y.X (m + 1)).obj j) :=
    coSemifree_level_subsingleton m L (m + 1) (by omega)
  have : IsIso (adj.counit.app L) := by
    refine (isIso_iff_yoneda_map_bijective _).2 fun T => ⟨fun x x' hxx' => ?_, fun c => ?_⟩
    · change x ≫ _ = x' ≫ _ at hxx'
      have h1 : concLift Y x hY = concLift Y x' hY := (adj.homEquiv _ L).symm.injective (by
        rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, concLift_eval,
          concLift_eval, Category.assoc, Category.assoc, hxx'])
      have h2 := congrArg (fun φ => concι T ≫ (evaluation m).map φ) h1
      simpa only [concLift_eval, ← Category.assoc, concι_π, Category.id_comp] using h2
    · refine ⟨concι T ≫ (evaluation m).map (adj.homEquiv _ L (concπ T ≫ c)), ?_⟩
      have e : (evaluation m).map (adj.homEquiv _ L (concπ T ≫ c)) ≫ adj.counit.app L =
          concπ T ≫ c := by
        simpa only [Adjunction.homEquiv_counit] using
          (adj.homEquiv _ L).symm_apply_apply (concπ T ≫ c)
      change (concι T ≫ _) ≫ _ = c
      rw [Category.assoc, e, ← Category.assoc, concι_π, Category.id_comp]
  exact ⟨(Under.forget _ ⋙ Action.forget _ _).mapIso (asIso (adj.counit.app L))⟩

end Concentrated

/-- `P_m` of the one-point `Σₘ`-simplicial set is the trivial (terminal) spectrum. -/
theorem coSemifree_terminal (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint]
    {L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))} (hL : IsTerminal L) :
    Nonempty (IsTerminal ((coSemifree m).obj L)) := by
  have : PreservesLimitsOfSize.{0, 0} (coSemifree.{u} m) :=
    (Adjunction.ofIsLeftAdjoint (evaluation.{u} m)).rightAdjoint_preservesLimits
  exact ⟨IsTerminal.isTerminalObj (coSemifree m) L hL⟩

/-- `R_m` of the one-point simplicial set is the trivial (terminal) spectrum. -/
theorem coFree_terminal (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint] (K : PointedSSet.{u})
    (hK : ∀ j, Subsingleton (K.right.obj j)) : Nonempty (IsTerminal ((coFree m).obj K)) := by
  have hsub : ∀ {A : SSet.{u}} (f g : A ⟶ piLevel (Equiv.Perm (Fin m)) fun _ => K.right),
      f = g := fun _ _ => NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ =>
        funext fun _ => (hK j).allEq _ _)
  have hT : IsTerminal ((coinduced m).obj K) := IsTerminal.ofUniqueHom
    (fun A => Under.homMk
      ⟨{ app := fun j => TypeCat.ofHom fun _ _ => K.hom.app j PUnit.unit
         naturality := fun _ j' _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
           (hK j').allEq _ _ }, fun _ => hsub _ _⟩ (Action.Hom.ext (hsub _ _)))
    (fun _ _ => Under.UnderMorphism.ext (Action.Hom.ext (hsub _ _)))
  exact coSemifree_terminal m hT

/-- The coinduced action is not trivial: with two distinct simplices, the transposition of `Σ₂`
moves a point of `map(Σ₂₊, K)`. -/
theorem coinducedρ_swap_ne (K : SSet.{u}) (j : SimplexCategoryᵒᵖ) (a b : K.obj j) (hab : a ≠ b) :
    ∃ φ : (piLevel (Equiv.Perm (Fin 2)) fun _ => K).obj j,
      (coinducedρ 2 K (Equiv.swap 0 1)).app j φ ≠ φ := by
  refine ⟨fun δ => if δ = 1 then a else b, fun h => hab ?_⟩
  have h1 := congrFun h 1
  have hs : (1 : Equiv.Perm (Fin 2)) * Equiv.swap 0 1 ≠ 1 := by decide
  change (if (1 : Equiv.Perm (Fin 2)) * Equiv.swap 0 1 = 1 then a else b) =
    (if (1 : Equiv.Perm (Fin 2)) = 1 then a else b) at h1
  rw [if_neg hs, if_pos rfl] at h1
  exact h1.symm

/-- The `2`-truncated sphere spectrum `τ_{≤2} S`: levels `Sⁿ = (Δ[1]/∂Δ[1])^∧n` for `n ≤ 2`, `Σₙ`
permuting coordinates, `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` for `n < 2` appending the circle coordinate.
Catalogue: ht-def-k-truncated-symmetric-spectrum-and-its-category-sp-k. -/
noncomputable def truncatedSphere_prepWitness : Truncated.{0} 2 :=
  (truncation 2).obj SSet.SymmetricSpectrum.sphereSpectrum

/-- The identity morphism of `τ_{≤2} S` in `Sp_{≤2}`: levelwise identities of `S⁰`, `S¹`, `S²`,
compatible with the two genuine structure maps `σ₀`, `σ₁`.
Catalogue: ht-def-k-truncated-symmetric-spectrum-and-its-category-sp-k. -/
noncomputable def truncatedSphereId_prepWitness :
    Truncated.Hom truncatedSphere_prepWitness truncatedSphere_prepWitness :=
  𝟙 truncatedSphere_prepWitness

/-- Level `1` of `τ_{≤2} S` is the simplicial circle `S¹` of the sphere spectrum (not a point).
Catalogue: ht-def-k-truncated-symmetric-spectrum-and-its-category-sp-k. -/
theorem truncatedSphere_prepWitness_X_one :
    truncatedSphere_prepWitness.X 1 = SSet.SymmetricSpectrum.sphereSpectrum.X 1 := rfl

/-- The `j`-simplices of `X ⊗ Δ[1]` collapsed in `X ∧ S¹`: those on `* ⊗ Δ[1]` and on
`X ⊗ ∂Δ[1]`. -/
def truncSmashCircleBad (X : SSet.{u}) (x₀ : 𝟙_ SSet.{u} ⟶ X) (j : SimplexCategoryᵒᵖ) :
    Set ((X ⊗ Δ[1] : SSet.{u}).obj j) :=
  {p | p.1 = x₀.app j PUnit.unit ∨ p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj j}

/-- The collapsed simplices of `X ⊗ Δ[1]` form a simplicial subset. -/
theorem truncSmashCircleBad_map (X : SSet.{u}) (x₀ : 𝟙_ SSet.{u} ⟶ X)
    {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') (p : (X ⊗ Δ[1] : SSet.{u}).obj j)
    (hp : p ∈ truncSmashCircleBad X x₀ j) :
    (X ⊗ Δ[1] : SSet.{u}).map θ p ∈ truncSmashCircleBad X x₀ j' := by
  rcases hp with hx | ht
  · exact Or.inl ((congrArg (fun x => X.map θ x) hx).trans
      (NatTrans.naturality_apply x₀ θ PUnit.unit).symm)
  · exact Or.inr ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)

/-- The smash product `X ∧ S¹ = (X ⊗ Δ[1])/(* ⊗ Δ[1] ∪ X ⊗ ∂Δ[1])`, `S¹ = Δ[1]/∂Δ[1]`. -/
def truncSmashCircle (X : SSet.{u}) (x₀ : 𝟙_ SSet.{u} ⟶ X) : SSet.{u} where
  obj j := Quotient (Setoid.collapse (truncSmashCircleBad X x₀ j))
  map {j j'} θ := TypeCat.ofHom (Quotient.map ((X ⊗ Δ[1] : SSet.{u}).map θ) (by
    rintro p q (rfl | ⟨hp, hq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨truncSmashCircleBad_map X x₀ θ p hp, truncSmashCircleBad_map X x₀ θ q hq⟩))
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.ind with | _ p => ?_
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, CategoryTheory.Functor.map_id, id_apply,
      Quotient.map_mk]
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.ind with | _ p => ?_
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Functor.map_comp, comp_apply,
      Quotient.map_mk]

/-- The quotient map `X ⊗ Δ[1] → X ∧ S¹`. -/
def truncSmashCircleπ (X : SSet.{u}) (x₀ : 𝟙_ SSet.{u} ⟶ X) :
    X ⊗ Δ[1] ⟶ truncSmashCircle X x₀ where
  app _ := TypeCat.ofHom fun p => Quotient.mk _ p
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The basepoint of `X ∧ S¹`, the collapsed class. -/
def truncSmashCircleBase (X : SSet.{u}) (x₀ : 𝟙_ SSet.{u} ⟶ X) :
    𝟙_ SSet.{u} ⟶ truncSmashCircle X x₀ where
  app j := TypeCat.ofHom fun _ => Quotient.mk _ (x₀.app j PUnit.unit, stdSimplex.const 1 0 j)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ =>
    Quotient.sound (Or.inr ⟨Or.inl rfl, truncSmashCircleBad_map X x₀ θ _ (Or.inl rfl)⟩)

/-- A collapsed simplex goes to the basepoint of `X ∧ S¹`. -/
theorem truncSmashCircle_bad_eq (X : SSet.{u}) (x₀ : 𝟙_ SSet.{u} ⟶ X) (j : SimplexCategoryᵒᵖ)
    (p : (X ⊗ Δ[1] : SSet.{u}).obj j) (hp : p ∈ truncSmashCircleBad X x₀ j) :
    (truncSmashCircleπ X x₀).app j p = (truncSmashCircleBase X x₀).app j PUnit.unit :=
  Quotient.sound (Or.inr ⟨hp, Or.inl rfl⟩)

/-- The encoding of based maps out of `X ∧ S¹` (`S¹ = Δ[1]/∂Δ[1]`): precomposition with the
quotient map `X ⊗ Δ[1] → X ∧ S¹` is a bijection from based maps `X ∧ S¹ → Y` onto the maps
`X ⊗ Δ[1] → Y` that are constant at the basepoint on `* ⊗ Δ[1]` and on `X ⊗ ∂Δ[1]` (the fields
`σ_base` and `σ_boundary` of `Truncated`). -/
theorem truncSmashCircle_basedMaps (X Y : SSet.{u}) (x₀ : 𝟙_ SSet.{u} ⟶ X)
    (y₀ : 𝟙_ SSet.{u} ⟶ Y) :
    ∃ e : {s : truncSmashCircle X x₀ ⟶ Y // truncSmashCircleBase X x₀ ≫ s = y₀} ≃
      {g : X ⊗ Δ[1] ⟶ Y // (x₀ ▷ Δ[1]) ≫ g = toUnit _ ≫ y₀ ∧
        (X ◁ (∂Δ[1]).ι) ≫ g = toUnit _ ≫ y₀},
      ∀ s, (e s).1 = truncSmashCircleπ X x₀ ≫ s.1 := by
  have bad (g : X ⊗ Δ[1] ⟶ Y) (h1 : (x₀ ▷ Δ[1]) ≫ g = toUnit _ ≫ y₀)
      (h2 : (X ◁ (∂Δ[1]).ι) ≫ g = toUnit _ ≫ y₀) (j : SimplexCategoryᵒᵖ)
      (p : (X ⊗ Δ[1] : SSet.{u}).obj j) (hp : p ∈ truncSmashCircleBad X x₀ j) :
      g.app j p = y₀.app j PUnit.unit := by
    obtain ⟨x, t⟩ := p
    rcases hp with hx | ht
    · change x = x₀.app j PUnit.unit at hx
      subst hx
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 j) ⟨PUnit.unit, t⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h2 j) ⟨x, ⟨t, ht⟩⟩
  refine ⟨{ toFun := fun s => ⟨truncSmashCircleπ X x₀ ≫ s.1, ?_, ?_⟩
            invFun := fun g => ⟨{ app := fun j => TypeCat.ofHom (Quotient.lift (g.1.app j) ?_)
                                  naturality := ?_ }, ?_⟩
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl⟩
  · refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => ?_)
    refine (congrArg (s.1.app j) (truncSmashCircle_bad_eq X x₀ j _ (Or.inl rfl))).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.2 j) z
  · refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ => ?_)
    refine (congrArg (s.1.app j) (truncSmashCircle_bad_eq X x₀ j _ (Or.inr b.2))).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.2 j) PUnit.unit
  · rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · exact (bad g.1 g.2.1 g.2.2 j p hp).trans (bad g.1 g.2.1 g.2.2 j q hq).symm
  · intro j j' θ
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using Quotient.ind with | _ p => ?_
    exact NatTrans.naturality_apply g.1 θ p
  · exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ =>
      bad g.1 g.2.1 g.2.2 j _ (Or.inl rfl))
  · intro s
    refine Subtype.ext (NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x => ?_))
    induction x using Quotient.ind with | _ p => ?_
    rfl
  · intro g
    exact Subtype.ext (NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- The encoding of `σₙ : Xₙ ∧ S¹ → Xₙ₊₁` in `Truncated`: for every `n + 1 ≤ k` the field
`E.σ n h : Xₙ ⊗ Δ[1] → Xₙ₊₁` is `π ≫ σ̄` for exactly one based `σ̄ : Xₙ ∧ S¹ → Xₙ₊₁`. -/
theorem truncated_σ_factors_smashCircle {k : ℕ} (E : Truncated.{u} k) (n : ℕ) (h : n + 1 ≤ k) :
    ∃! s : truncSmashCircle (E.X ⟨n, by omega⟩) (E.base ⟨n, by omega⟩) ⟶ E.X ⟨n + 1, by omega⟩,
      truncSmashCircleBase _ _ ≫ s = E.base ⟨n + 1, by omega⟩ ∧
        truncSmashCircleπ _ _ ≫ s = E.σ n h := by
  obtain ⟨e, he⟩ := truncSmashCircle_basedMaps (E.X ⟨n, by omega⟩) (E.X ⟨n + 1, by omega⟩)
    (E.base ⟨n, by omega⟩) (E.base ⟨n + 1, by omega⟩)
  let g : {g : E.X ⟨n, by omega⟩ ⊗ Δ[1] ⟶ E.X ⟨n + 1, by omega⟩ //
      (E.base ⟨n, by omega⟩ ▷ Δ[1]) ≫ g = toUnit _ ≫ E.base ⟨n + 1, by omega⟩ ∧
        (E.X ⟨n, by omega⟩ ◁ (∂Δ[1]).ι) ≫ g = toUnit _ ≫ E.base ⟨n + 1, by omega⟩} :=
    ⟨E.σ n h, E.σ_base n h, E.σ_boundary n h⟩
  refine ⟨(e.symm g).1, ⟨(e.symm g).2, (he _).symm.trans (congrArg Subtype.val
    (e.apply_symm_apply g))⟩, fun s hs => ?_⟩
  have : e ⟨s, hs.1⟩ = g := Subtype.ext ((he _).trans hs.2)
  exact congrArg Subtype.val ((e.symm_apply_eq.mpr this.symm).symm)

/-- At the top edge `n + 1 = k` of `τ_{≤2} S` (`n = 1`, `k = 2`, `S` the sphere spectrum): the
structure map `σ₁ : S¹ ⊗ Δ[1] → S²` is `π ≫ σ̄` for exactly one based `σ̄ : S¹ ∧ S¹ → S²`. -/
theorem truncatedSphere_σ_one_factors_smashCircle :
    ∃! s : truncSmashCircle (((truncation.{u} 2).obj SSet.SymmetricSpectrum.sphereSpectrum).X
        ⟨1, by omega⟩) (((truncation.{u} 2).obj SSet.SymmetricSpectrum.sphereSpectrum).base
          ⟨1, by omega⟩) ⟶ ((truncation.{u} 2).obj SSet.SymmetricSpectrum.sphereSpectrum).X
            ⟨2, by omega⟩,
      truncSmashCircleBase _ _ ≫ s =
          ((truncation.{u} 2).obj SSet.SymmetricSpectrum.sphereSpectrum).base ⟨2, by omega⟩ ∧
        truncSmashCircleπ _ _ ≫ s =
          ((truncation.{u} 2).obj SSet.SymmetricSpectrum.sphereSpectrum).σ 1 le_rfl :=
  truncated_σ_factors_smashCircle ((truncation.{u} 2).obj SSet.SymmetricSpectrum.sphereSpectrum)
    1 le_rfl

end SSet.SymmetricSpectrum.Sanity

namespace SSet.SymmetricRingSpectrum.Sanity

variable (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (f : Δ[1] ⟶ K)
  (hf : (∂Δ[1]).ι ≫ f = toUnit _ ≫ k₀)

/-- Degenerate case: `S(K, f)₀ = K^∧0 = S⁰` has two points, `ι₀` is not the basepoint. -/
theorem smashPowers_ι₀_ne_base (j : SimplexCategoryᵒᵖ) :
    (smashPowers K k₀ f hf).ι₀.app j PUnit.unit ≠
      ((smashPowers K k₀ f hf).base 0).app j PUnit.unit := by
  intro h
  rcases Quotient.exact h with h | ⟨⟨i, _⟩, _⟩
  · cases h
  · exact i.elim0

/-- `ι₁ = f`: a simplex `t` with `f t` off the basepoint of `K` has `ι₁ t` off the basepoint. -/
theorem smashPowers_ι₁_ne_base (j : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj j)
    (ht : f.app j t ≠ k₀.app j PUnit.unit) :
    (smashPowers K k₀ f hf).ι₁.app j t ≠ ((smashPowers K k₀ f hf).base 1).app j PUnit.unit := by
  intro h
  rcases Quotient.exact h with h | ⟨⟨i, hi⟩, _⟩
  · cases h
  · exact ht hi

/-- Degenerate case: for `K` the point, every positive smash power `K^∧(n+1)` is the point. -/
theorem smashPow_point (n : ℕ) (j : SimplexCategoryᵒᵖ)
    (x : (smashPow (𝟙_ SSet.{u}) (𝟙 _) (n + 1)).obj j) : x = Quotient.mk _ none := by
  induction x using Quotient.ind with | _ p => ?_
  refine Quotient.sound (Or.inr ⟨?_, True.intro⟩)
  cases p with
  | none => exact True.intro
  | some v => exact Exists.intro 0 rfl

/-- `S(K, f)` is commutative: `μ_{q,p} ∘ twist = χ_{p,q} ∘ μ_{p,q}`. -/
theorem smashPowers_comm (p q : ℕ) :
    lift (snd _ _) (fst _ _) ≫ (smashPowers K k₀ f hf).μ q p (p + q) (Nat.add_comm q p) =
      (smashPowers K k₀ f hf).μ p q (p + q) rfl ≫
        ((smashPowers K k₀ f hf).act (p + q) (Equiv.Perm.blockShuffle p q)).hom := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
  induction x using Quotient.ind with | _ a => ?_
  induction y using Quotient.ind with | _ b => ?_
  cases a with
  | none => cases b <;> rfl
  | some v =>
    cases b with
    | none => rfl
    | some w =>
      refine Quotient.sound (Or.inl (congrArg some (funext fun i => ?_)))
      change Fin.append w v (Fin.cast (Nat.add_comm q p).symm i) =
        Fin.append v w (Fin.cast rfl ((Equiv.Perm.blockShuffle p q).symm i))
      obtain ⟨c, rfl⟩ := (Equiv.Perm.blockShuffle p q).surjective i
      rw [Equiv.symm_apply_apply]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) c
      · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd,
          finCongr_apply, Fin.cast_eq_self, Fin.append_left]
        rw [show Fin.cast (Nat.add_comm q p).symm (Fin.cast (Nat.add_comm q p)
          (Fin.natAdd q a)) = Fin.natAdd q a from Fin.ext rfl, Fin.append_right]
      · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_natAdd,
          finCongr_apply, Fin.cast_eq_self, Fin.append_right]
        rw [show Fin.cast (Nat.add_comm q p).symm (Fin.cast (Nat.add_comm q p)
          (Fin.castAdd p b)) = Fin.castAdd p b from Fin.ext rfl, Fin.append_left]

section Circle

open SSet.OpenCube

/-- A representative of a `j`-simplex of `(S¹)^∧n` as a simplex of `Sⁿ = Δ[1]ⁿ/∂`: a tuple
of non-base simplices of `S¹` gives their coordinates, anything else the basepoint. -/
def circlePowToSphere (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    Option (Fin n → Option (OpenCube.{u} 1 j)) → Option (OpenCube.{u} n j) := fun p =>
  match p with
  | none => none
  | some v => if h : ∀ i, (v i).isSome then
      some ⟨fun i => ((v i).get (h i)).1 0, fun i => ((v i).get (h i)).2 0⟩ else none

/-- A `j`-simplex of `Sⁿ` as a tuple of `j`-simplices of `S¹`. -/
def sphereToCirclePow (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    Option (OpenCube.{u} n j) → Option (Fin n → Option (OpenCube.{u} 1 j)) := fun w =>
  w.map fun w i => some ⟨fun _ => w.1 i, fun _ => w.2 i⟩

/-- `S(S¹, Id) = S`, levelwise and `Σₙ`-equivariantly: for `K = S¹ = Δ[1]/∂Δ[1]` and
`f = ι₁` the quotient map, `S(S¹, ι₁)ₙ = (S¹)^∧n ≅ Sⁿ` compatibly with the `Σₙ`-actions. -/
theorem smashPowers_circle_level_iso (n : ℕ) :
    ∃ e : (smashPowers (sphereLevel.{u} 1) (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.base 1)
        SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₁
        SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₁_boundary).R n ≅
          SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.R n,
      ∀ γ, ((smashPowers (sphereLevel.{u} 1) (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.base 1)
        SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₁
        SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₁_boundary).act n γ).hom ≫ e.hom =
          e.hom ≫ (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.act n γ).hom := by
  have bad (j : SimplexCategoryᵒᵖ) (p : Option (Fin n → Option (OpenCube.{u} 1 j)))
      (hp : p ∈ smashPowBad (sphereLevel.{u} 1)
        (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.base 1) n j) :
      circlePowToSphere n j p = none := by
    cases p with
    | none => rfl
    | some v =>
      obtain ⟨i, hi⟩ := hp
      refine dif_neg fun h => ?_
      have := h i
      rw [show v i = none from hi] at this
      exact Bool.false_ne_true this
  have all_some (j : SimplexCategoryᵒᵖ) (c : Fin n → OpenCube.{u} 1 j) :
      circlePowToSphere n j (some fun i => some (c i)) =
        some ⟨fun i => (c i).1 0, fun i => (c i).2 0⟩ :=
    dif_pos fun _ => rfl
  have not_all_some (j : SimplexCategoryᵒᵖ) (v : Fin n → Option (OpenCube.{u} 1 j))
      (h : ¬∀ i, (v i).isSome) : circlePowToSphere n j (some v) = none :=
    dif_neg h
  have normalize_of_interior {m : ℕ} {k : SimplexCategoryᵒᵖ}
      (v : Fin m → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
      normalize v = some ⟨v, h⟩ :=
    dif_pos h
  have normalize_of_not_interior {m : ℕ} {k : SimplexCategoryᵒᵖ}
      (v : Fin m → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
      normalize v = none :=
    dif_neg h
  have ns (j : SimplexCategoryᵒᵖ) (v : Fin n → Option (OpenCube.{u} 1 j)) (i : Fin n)
      (hi : v i = none) : ¬∀ i, (v i).isSome := fun h => by
    have := h i
    rw [hi] at this
    exact Bool.false_ne_true this
  have split (j : SimplexCategoryᵒᵖ) (v : Fin n → Option (OpenCube.{u} 1 j)) :
      (∃ c : Fin n → OpenCube.{u} 1 j, v = fun i => some (c i)) ∨ ∃ i, v i = none := by
    by_cases h : ∀ i, (v i).isSome
    · exact Or.inl ⟨fun i => (v i).get (h i), funext fun i => (Option.some_get (h i)).symm⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact Or.inr ⟨i, Option.not_isSome_iff_eq_none.mp hi⟩
  let E : ∀ j, Quotient (Setoid.collapse (smashPowBad (sphereLevel.{u} 1)
      (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.base 1) n j)) ≃ Option (OpenCube.{u} n j) :=
    fun j =>
    { toFun := Quotient.lift (circlePowToSphere n j) (by
        rintro p q (rfl | ⟨hp, hq⟩)
        · rfl
        · exact (bad j p hp).trans (bad j q hq).symm)
      invFun := fun w => Quotient.mk _ (sphereToCirclePow n j w)
      left_inv := fun x => by
        induction x using Quotient.ind with | _ p => ?_
        cases p with
        | none => rfl
        | some v =>
          rcases split j v with ⟨c, rfl⟩ | ⟨i, hi⟩
          · change Quotient.mk _ (sphereToCirclePow n j (circlePowToSphere n j _)) = _
            erw [all_some]
            exact congrArg (Quotient.mk _) (congrArg some (funext fun i => congrArg some
              (Subtype.ext (funext fun i' => by rw [Fin.fin_one_eq_zero i']))))
          · change Quotient.mk _ (sphereToCirclePow n j (circlePowToSphere n j _)) = _
            erw [not_all_some j v (ns j v i hi)]
            exact Quotient.sound (Or.inr ⟨True.intro, ⟨i, hi⟩⟩)
      right_inv := fun w => by
        cases w with
        | none => rfl
        | some w => exact all_some j fun i => ⟨fun _ => w.1 i, fun _ => w.2 i⟩ }
  refine ⟨NatIso.ofComponents (fun j => (E j).toIso) fun {j j'} θ => ?_, fun γ => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using Quotient.ind with | _ p => ?_
    cases p with
    | none => rfl
    | some v =>
      rcases split j v with ⟨c, rfl⟩ | ⟨i, hi⟩
      · change circlePowToSphere n j' (some fun i => normalize fun i' =>
          (Δ[1] : SSet.{u}).map θ ((c i).1 i')) =
            lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i))
              (circlePowToSphere n j (some fun i => some (c i)))
        rw [all_some]
        by_cases hθ : ∀ i, CubeInterior j' ((Δ[1] : SSet.{u}).map θ ((c i).1 0))
        · have hn (i : Fin n) : normalize (fun i' => (Δ[1] : SSet.{u}).map θ ((c i).1 i')) =
              some ⟨fun _ => (Δ[1] : SSet.{u}).map θ ((c i).1 0), fun _ => hθ i⟩ :=
            (normalize_of_interior _ fun i' => by rw [Fin.fin_one_eq_zero i']; exact hθ i).trans
              (congrArg some (Subtype.ext (funext fun i' => by rw [Fin.fin_one_eq_zero i'])))
          simp only [hn]
          rw [all_some]
          exact (normalize_of_interior _ hθ).symm
        · obtain ⟨i, hi⟩ := not_forall.mp hθ
          refine (not_all_some j' _ (ns j' _ i ?_)).trans (normalize_of_not_interior _ hθ).symm
          exact normalize_of_not_interior _ fun h' => hi (h' 0)
      · change circlePowToSphere n j'
            (some fun i => lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (v i)) =
          lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (circlePowToSphere n j (some v))
        rw [not_all_some j v (ns j v i hi)]
        refine not_all_some j' _ fun h => ?_
        have := h i
        rw [hi] at this
        exact Bool.false_ne_true this
  · refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x => ?_)
    induction x using Quotient.ind with | _ p => ?_
    cases p with
    | none => rfl
    | some v =>
      rcases split j v with ⟨c, rfl⟩ | ⟨i, hi⟩
      · change circlePowToSphere n j (some fun i => some (c (γ.symm i))) =
          lift (fun v i => v (γ.symm i)) (circlePowToSphere n j (some fun i => some (c i)))
        rw [all_some, all_some]
        exact (normalize_of_interior _ fun i => (c (γ.symm i)).2 0).symm
      · change circlePowToSphere n j (some fun i => v (γ.symm i)) =
          lift (fun v i => v (γ.symm i)) (circlePowToSphere n j (some v))
        rw [not_all_some j v (ns j v i hi)]
        refine not_all_some j _ fun h => ?_
        have := h (γ i)
        rw [Equiv.symm_apply_apply, hi] at this
        exact Bool.false_ne_true this

end Circle

end SSet.SymmetricRingSpectrum.Sanity

namespace Projectivization.Sanity

open MvPolynomial

/-- Constants multiply to constants: `⟨1⟩ ⊗ ⟨1⟩ = ⟨1⟩`, so `ιₙ` is the `n`-fold product of `ι₁`. -/
theorem constantLine_mul (n m : ℕ) :
    symmetricAlgebraMul n m (constantLine n) (constantLine m) = constantLine (n + m) :=
  (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by simp⟩

/-- The second factor occupies the last variables: `⟨1⟩ ⊗ ⟨x₁⟩ = ⟨x₂⟩` in `Sym(ℂ²)`. -/
theorem constantLine_mul_X :
    symmetricAlgebraMul 1 1 (constantLine 1) (mk ℂ (X 0) (X_ne_zero 0)) =
      mk ℂ (X 1) (X_ne_zero 1) :=
  (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by simp only [one_smul, map_one, one_mul, rename_X]; rfl⟩

/-- The line of constants is `Σₙ`-invariant. -/
theorem permLine_constantLine (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    permLine n γ (constantLine n) = constantLine n :=
  (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by simp⟩

end Projectivization.Sanity

namespace SSet.SymmetricSpectrum.Sanity

open FoundationalLemmas.SymmetricTruncation in
/-- `r_k` is right adjoint to `τ_{≤k}`, and truncating `r_k E` gives `E` back, structure maps
included. -/
theorem truncation_rightExtension_adjunction (k : ℕ) :
    Nonempty (truncation.{u} k ⊣ rightExtension k) ∧
      Nonempty (rightExtension.{u} k ⋙ truncation k ≅ 𝟭 _) :=
  ⟨⟨truncationAdjunction k⟩, ⟨rightExtensionTruncationIso k⟩⟩

open FoundationalLemmas.SymmetricTruncation in
/-- Every truncated symmetric spectrum is the truncation of a symmetric spectrum: nothing is
missing from its axioms. -/
theorem truncated_exists_spectrum (k : ℕ) (E : Truncated.{u} k) :
    ∃ X : SSet.SymmetricSpectrum.{u}, Nonempty ((truncation k).obj X ≅ E) :=
  exists_truncation_iso k E

open FoundationalLemmas.SymmetricTruncation in
/-- The product used for the levels of `r_k` is the categorical product of simplicial sets. -/
theorem piLevel_isLimit (ι : Type) (Y : ι → SSet.{u}) :
    Nonempty (IsLimit (Fan.mk (f := Y) (piLevel ι Y) fun i ↦
      { app := fun j ↦ TypeCat.ofHom fun y : (piLevel ι Y).obj j ↦ y i
        naturality := fun _ _ _ ↦ rfl })) :=
  nonempty_isLimit_piLevel ι Y

end SSet.SymmetricSpectrum.Sanity

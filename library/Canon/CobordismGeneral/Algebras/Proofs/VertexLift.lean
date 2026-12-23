import Canon.CobordismGeneral.Algebras.Proofs.ChainModel
import Canon.CobordismGeneral.Algebras.Proofs.Family
import Canon.CobordismGeneral.Algebras.Proofs.SegalCategories

/-!
# Isomorphisms at the vertices lift

Given a chain of bimodules, or a family of them, and an isomorphism of each of its vertices with
another one, there is an isomorphic chain, or family, with exactly the other vertices, and the
isomorphism restricts to the given ones: only the carriers change.

## Main results

* `CobordismGeneral.Algebras.Chain.exists_lift`: for chains.
* `CobordismGeneral.Algebras.Family.exists_transport`: a family moves along isomorphisms of all
  its chains.
* `CobordismGeneral.Algebras.Family.exists_lift`: for families, at every set of labels.
* `CobordismGeneral.Algebras.isGroupoid_familyFunctor`: families without arrows form a groupoid.
* `CobordismGeneral.Algebras.liftsVertices_familyFunctor`: the same as a property of the
  simplicial category of families.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k] {m p : ℕ}

/-- The map of vertices picking the vertex `i`. -/
abbrev vertexMap (i : Fin (p + 1)) : Fin (0 + 1) →o Fin (p + 1) :=
  OrderHom.const (Fin (0 + 1)) i

namespace Chain

/-- The components of an equality of chains keep the vectors. -/
theorem eqToHom_app_coe {q : ℕ} {C D : Chain k q} (h : C = D) {i j : Fin (q + 1)} (hij : i ≤ j)
    (x : C.car i j hij) : (Hom.app (eqToHom h) hij x : CountableSpace k) = x := by
  subst h
  rfl

/-- Chains with vertices isomorphic to those of a chain are the vertices of an isomorphic
chain, by an isomorphism over the given ones. -/
theorem exists_lift (C : Chain k p) (b : Fin (p + 1) → Chain k 0)
    (β : ∀ i, (restrict (vertexMap i)).obj C ≅ b i) :
    ∃ (D : Chain k p) (φ : C ≅ D) (h : ∀ i, (restrict (vertexMap i)).obj D = b i),
      ∀ i, (restrict (vertexMap i)).map φ.hom = (β i).hom ≫ eqToHom (h i).symm := by
  classical
  let car : ∀ i j : Fin (p + 1), i ≤ j → Submodule k (CountableSpace k) := fun i j hij =>
    if i = j then (b i).car 0 0 le_rfl else C.car i j hij
  have hdiag : ∀ i, car i i le_rfl = (b i).car 0 0 le_rfl := fun i => if_pos rfl
  have key : ∀ i j (hij : i ≤ j), ∃ e : C.car i j hij ≃ₗ[k] car i j hij,
      ∀ h : i = j, ∀ (x : C.car i i le_rfl) (x' : C.car i j hij),
        (x : CountableSpace k) = x' →
          (e x' : CountableSpace k) = Hom.app (β i).hom (le_refl (0 : Fin (0 + 1))) x := by
    intro i j hij
    by_cases h : i = j
    · subst h
      refine ⟨(isoApp (β i) (le_refl (0 : Fin (0 + 1)))).trans
        (LinearEquiv.ofEq _ _ (hdiag i).symm), fun _ x x' hx => ?_⟩
      obtain rfl : x = x' := Subtype.ext hx
      rfl
    · exact ⟨LinearEquiv.ofEq _ _ (if_neg h).symm, fun h' => absurd h' h⟩
  choose e he using key
  obtain ⟨D, φ, hD, hφ⟩ := C.exists_transport car e
  have hval : ∀ i (x : C.car i i le_rfl),
      (Hom.app φ.hom le_rfl x : CountableSpace k) =
        Hom.app (β i).hom (le_refl (0 : Fin (0 + 1))) x := fun i x =>
    (hφ i i le_rfl x).trans (he i i le_rfl rfl x x rfl)
  have hb : ∀ i, (restrict (vertexMap i)).obj D = b i := by
    intro i
    refine ext_of_vectors ?_ ?_ ?_
    · funext a c hac
      obtain rfl : a = 0 := Fin.eq_zero a
      obtain rfl : c = 0 := Fin.eq_zero c
      exact (congrFun (congrFun (congrFun hD i) i) le_rfl).trans (hdiag i)
    · intro a
      obtain rfl : a = 0 := Fin.eq_zero a
      change (D.one i : CountableSpace k) = _
      rw [← φ.hom.map_one i, hval, ← (β i).hom.map_one 0]
      rfl
    · intro a c l hac hcl x y x' y' hx hy
      obtain rfl : a = 0 := Fin.eq_zero a
      obtain rfl : c = 0 := Fin.eq_zero c
      obtain rfl : l = 0 := Fin.eq_zero l
      obtain ⟨u, rfl⟩ := (φ.hom.bijective i).2 x
      obtain ⟨v, rfl⟩ := (φ.hom.bijective i).2 y
      have hu : Hom.app (β i).hom (le_refl (0 : Fin (0 + 1))) u = x' :=
        Subtype.ext ((hval i u).symm.trans hx)
      have hv : Hom.app (β i).hom (le_refl (0 : Fin (0 + 1))) v = y' :=
        Subtype.ext ((hval i v).symm.trans hy)
      change (D.comp le_rfl le_rfl (Hom.app φ.hom le_rfl u) (Hom.app φ.hom le_rfl v) :
        CountableSpace k) = _
      rw [← φ.hom.map_comp le_rfl le_rfl u v, hval, ← hu, ← hv,
        ← (β i).hom.map_comp (le_refl (0 : Fin (0 + 1))) (le_refl (0 : Fin (0 + 1))) u v]
      rfl
  refine ⟨D, φ, hb, fun i => hom_ext fun a c hac x => Subtype.ext ?_⟩
  obtain rfl : a = 0 := Fin.eq_zero a
  obtain rfl : c = 0 := Fin.eq_zero c
  rw [comp_app, LinearMap.comp_apply, eqToHom_app_coe]
  exact hval i x

end Chain

namespace Family

/-- The components of an equality of families are those of the equality of the chains. -/
theorem eqToHom_app {F G : Family k m p} (h : F = G) (S : Labels m) :
    Hom.app (eqToHom h) S = eqToHom (congrArg (fun F => F.chain S) h) := by
  subst h
  rfl

/-- Families with the same chains and, on vectors, the same products and generators are
equal. -/
theorem ext_of_vectors {F G : Family k m p} (hchain : F.chain = G.chain)
    (hmul : ∀ {S T U} (h : Labels.IsPartition S T U) {i j} (hij : i ≤ j)
      (x : (F.chain S).car i j hij) (y : (F.chain T).car i j hij) (x' : (G.chain S).car i j hij)
      (y' : (G.chain T).car i j hij), (x : CountableSpace k) = x' → (y : CountableSpace k) = y' →
        (F.mul h hij x y : CountableSpace k) = G.mul h hij x' y')
    (hgen : ∀ {i j} (hij : i ≤ j), (F.gen hij : CountableSpace k) = G.gen hij) : F = G := by
  obtain ⟨chain, mul, _, _, _, _, _, gen, _, _, _, _⟩ := F
  obtain ⟨chain', mul', _, _, _, _, _, gen', _, _, _, _⟩ := G
  cases hchain
  have h₁ : @mul = @mul' := by
    funext S T U h i j hij
    exact LinearMap.ext₂ fun x y => Subtype.ext (hmul h hij x y x y rfl rfl)
  have h₂ : @gen = @gen' := by
    funext i j hij
    exact Subtype.ext (hgen hij)
  cases h₁
  cases h₂
  rfl

/-- A family moves along isomorphisms of all its chains. -/
theorem exists_transport (F : Family k m p) (D : Labels m → Chain k p)
    (φ : ∀ S, F.chain S ≅ D S) :
    ∃ (G : Family k m p) (ψ : F ≅ G) (h : G.chain = D),
      ∀ S, Hom.app ψ.hom S = (φ S).hom ≫ eqToHom (congrFun h S).symm := by
  let e : ∀ (S : Labels m) {i j : Fin (p + 1)} (hij : i ≤ j),
      (F.chain S).car i j hij ≃ₗ[k] (D S).car i j hij := fun S _ _ hij =>
    Chain.isoApp (φ S) hij
  have ecomp : ∀ (S : Labels m) {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l) x y,
      (D S).comp hij hjl (e S hij x) (e S hjl y) =
        e S (hij.trans hjl) ((F.chain S).comp hij hjl x y) := fun S i j l hij hjl x y =>
    ((φ S).hom.map_comp hij hjl x y).symm
  have eone : ∀ S i, (D S).one i = e S le_rfl ((F.chain S).one i) := fun S i =>
    ((φ S).hom.map_one i).symm
  let G : Family k m p :=
    { chain := D
      mul := fun {S T U} h {i j} hij => ((F.mul h hij).compl₁₂ (e S hij).symm.toLinearMap
        (e T hij).symm.toLinearMap).compr₂ (e U hij).toLinearMap
      mul_comm := fun {S T U} h {i j} hij x y => by simp [← F.mul_comm h hij]
      mul_assoc := fun {S T R ST TR U} hST hTR h₁ h₂ {i j} hij x y z => by
        simp [F.mul_assoc hST hTR h₁ h₂ hij]
      interchange := fun {S T U} h {i j l} hij hjl x y x' y' => by
        obtain ⟨x, rfl⟩ := (e S hij).surjective x
        obtain ⟨y, rfl⟩ := (e T hij).surjective y
        obtain ⟨x', rfl⟩ := (e S hjl).surjective x'
        obtain ⟨y', rfl⟩ := (e T hjl).surjective y'
        simp [ecomp, F.interchange h hij hjl]
      mul_one := fun {S T U} h i => by simp [eone, F.mul_one h i]
      bijective := fun {S T U} h {i j} hij => by
        have he : TensorProduct.lift (((F.mul h hij).compl₁₂ (e S hij).symm.toLinearMap
              (e T hij).symm.toLinearMap).compr₂ (e U hij).toLinearMap) =
            (e U hij).toLinearMap ∘ₗ TensorProduct.lift (F.mul h hij) ∘ₗ
              (TensorProduct.congr (e S hij) (e T hij)).symm.toLinearMap :=
          TensorProduct.ext' fun x y => by simp
        rw [he]
        exact ((e U hij).bijective.comp (F.bijective h hij)).comp
          (TensorProduct.congr (e S hij) (e T hij)).symm.bijective
      gen := fun hij => e (Labels.empty m) hij (F.gen hij)
      mul_gen := fun hij x => by simp [F.mul_gen hij]
      comp_gen := fun hij hjl => by simp [ecomp, F.comp_gen hij hjl]
      gen_self := fun i => by simp [eone, F.gen_self i]
      gen_bijective := fun hij => by
        have he : (fun c : k => c • e (Labels.empty m) hij (F.gen hij)) =
            e (Labels.empty m) hij ∘ fun c => c • F.gen hij := funext fun c => (map_smul _ c _).symm
        rw [he]
        exact (e (Labels.empty m) hij).bijective.comp (F.gen_bijective hij) }
  refine ⟨G, ⟨⟨fun S => (φ S).hom, ?_, ?_⟩, ⟨fun S => (φ S).inv, ?_, ?_⟩,
    hom_ext fun S => (φ S).hom_inv_id, hom_ext fun S => (φ S).inv_hom_id⟩, rfl, fun S => ?_⟩
  · intro S T U h i j hij x y
    change e U hij (F.mul h hij x y) = e U hij
      (F.mul h hij ((e S hij).symm (e S hij x)) ((e T hij).symm (e T hij y)))
    simp
  · exact fun hij => rfl
  · intro S T U h i j hij x y
    exact (e U hij).symm_apply_apply _
  · intro i j hij
    exact (e (Labels.empty m) hij).symm_apply_apply _
  · exact (Category.comp_id _).symm

/-- Families with vertices isomorphic to those of a family are the vertices of an isomorphic
family, by an isomorphism over the given ones. -/
theorem exists_lift (F : Family k m p) (b : Fin (p + 1) → Family k m 0)
    (β : ∀ i, (pull (vertexMap i) id rfl).obj F ≅ b i) :
    ∃ (G : Family k m p) (ψ : F ≅ G) (h : ∀ i, (pull (vertexMap i) id rfl).obj G = b i),
      ∀ i, (pull (vertexMap i) id rfl).map ψ.hom = (β i).hom ≫ eqToHom (h i).symm := by
  choose D φ hD hφ using fun S : Labels m =>
    (F.chain S).exists_lift (fun i => (b i).chain S) fun i =>
      { hom := (β i).hom.app S
        inv := (β i).inv.app S
        hom_inv_id := congrArg (fun g => Hom.app g S) (β i).hom_inv_id
        inv_hom_id := congrArg (fun g => Hom.app g S) (β i).inv_hom_id }
  obtain ⟨G, ψ, hG, hψ⟩ := exists_transport F D φ
  have hvec : ∀ i (S : Labels m) {a c : Fin (0 + 1)} (hac : a ≤ c)
      (x : (F.chain S).car i i le_rfl),
      (Chain.Hom.app (ψ.hom.app S) (le_refl i) x : CountableSpace k) =
        Chain.Hom.app ((β i).hom.app S) hac x := by
    intro i S a c hac x
    obtain rfl : a = 0 := Fin.eq_zero a
    obtain rfl : c = 0 := Fin.eq_zero c
    rw [hψ S, Chain.comp_app, LinearMap.comp_apply, Chain.eqToHom_app_coe]
    have := congrArg (fun g => (Chain.Hom.app g (le_refl (0 : Fin (0 + 1))) x :
      CountableSpace k)) (hφ S i)
    refine (Eq.trans ?_ (this.trans ?_))
    · rfl
    · exact Chain.eqToHom_app_coe _ _ _
  have hb : ∀ i, (pull (vertexMap i) id rfl).obj G = b i := by
    intro i
    have hc : ((pull (vertexMap i) id rfl).obj G).chain = (b i).chain := funext fun S =>
      (congrArg (Chain.restrict (vertexMap i)).obj (congrFun hG S)).trans (hD S i)
    refine ext_of_vectors hc ?_ ?_
    · intro S T U h a c hac x y x' y' hx hy
      obtain ⟨u, rfl⟩ := ((ψ.hom.app S).bijective i).2 x
      obtain ⟨v, rfl⟩ := ((ψ.hom.app T).bijective i).2 y
      obtain rfl : Chain.Hom.app ((β i).hom.app S) hac u = x' :=
        Subtype.ext ((hvec i S hac u).symm.trans hx)
      obtain rfl : Chain.Hom.app ((β i).hom.app T) hac v = y' :=
        Subtype.ext ((hvec i T hac v).symm.trans hy)
      change (G.mul h (le_refl i) (Chain.Hom.app (ψ.hom.app S) (le_refl i) u)
        (Chain.Hom.app (ψ.hom.app T) (le_refl i) v) : CountableSpace k) = _
      rw [← ψ.hom.map_mul h (le_refl i) u v, hvec i U hac, ← (β i).hom.map_mul h hac u v]
      rfl
    · intro a c hac
      change (G.gen (le_refl i) : CountableSpace k) = _
      rw [← ψ.hom.map_gen (le_refl i), hvec i _ hac, ← (β i).hom.map_gen hac]
      rfl
  refine ⟨G, ψ, hb, fun i => hom_ext fun S => Chain.hom_ext fun a c hac x => Subtype.ext ?_⟩
  change (Chain.Hom.app (ψ.hom.app S) _ x : CountableSpace k) =
    Chain.Hom.app ((β i).hom.app S ≫ Hom.app (eqToHom (hb i).symm) S) hac x
  rw [Chain.comp_app, LinearMap.comp_apply, eqToHom_app, Chain.eqToHom_app_coe]
  exact hvec i S hac x

/-- A map of families is an isomorphism when all its maps of chains are. -/
theorem isIso_of_forall {F G : Family k m p} (f : F ⟶ G) (hf : ∀ S, IsIso (Hom.app f S)) :
    IsIso f := by
  have hinv : ∀ (S : Labels m) {i j} (hij : i ≤ j) (x : (F.chain S).car i j hij),
      Chain.Hom.app (inv (Hom.app f S)) hij (Chain.Hom.app (Hom.app f S) hij x) = x :=
    fun S _ _ hij x => LinearMap.congr_fun
      (congrArg (fun g => Chain.Hom.app g hij) (IsIso.hom_inv_id (Hom.app f S))) x
  refine ⟨⟨fun S => inv (Hom.app f S), fun {S T U} h {i j} hij x y => ?_, fun {i j} hij => ?_⟩,
    hom_ext fun S => IsIso.hom_inv_id (Hom.app f S),
    hom_ext fun S => IsIso.inv_hom_id (Hom.app f S)⟩
  · obtain ⟨u, rfl⟩ :=
      (Chain.isoApp (asIso (Hom.app f S)) hij).surjective x
    obtain ⟨v, rfl⟩ :=
      (Chain.isoApp (asIso (Hom.app f T)) hij).surjective y
    simp only [Chain.isoApp_apply, asIso_hom, ← f.map_mul h hij, hinv]
  · rw [← f.map_gen hij, hinv]

end Family

variable (k)

/-- All maps of families without arrows are invertible. -/
theorem isGroupoid_familyFunctor (m : SegalGamma) :
    IsGroupoid (((familyFunctor k).obj m).obj (op ⦋0⦌)) where
  all_isIso f := Family.isIso_of_forall f fun _ => Chain.isIso_of_zero _

/-- Isomorphisms lift along the vertices of the families, at every set of labels. -/
theorem liftsVertices_familyFunctor (k : Type) [Field k] (m : SegalGamma) (p : ℕ) :
    LiftsVertices ((familyFunctor k).obj m) p :=
  fun x b β => Family.exists_lift x b β

end CobordismGeneral.Algebras
